import PyLean.Registry
import PyLean.UnicodeObj.FormatProps
import PyLean.UnicodeObj.FormatFloat
import PyLean.UnicodeObj.FormatPercentProps
import PyLean.UnicodeObj.FormatPercentArg
import PyLean.UnicodeObj.FormatPercentBytes
import PyLean.UnicodeObj.FormatPercentLoop
import PyLean.UnicodeObj.FormatStrProps
import PyLean.UnicodeObj.StrFormatDoc
import PyLean.UnicodeObj.IntFormatDoc
import PyLean.UnicodeObj.FormatNumErrors
import PyLean.UnicodeObj.FormatEntryDoc
import PyLean.UnicodeObj.FormatComplexDoc
import PyLean.UnicodeObj.FormatLocaleWit
import PyLean.UnicodeObj.FormatDtsGuard
import PyLean.UnicodeObj.FormatStrWit
import PyLean.UnicodeObj.FormatStrGrammarWrong
import PyLean.UnicodeObj.FormatFloatImpl

/-! Registry entries of the formatting slice. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def formatEntries : List Entry := [
  { id := "unicodeobj-format-nul-presentation-type", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "A format spec ending in NUL is rejected by float and complex, as it is by int and str."
    source := "the presentation types of Doc/library/string.rst; int and str as twins"
    status := .refuted, prop := ``FormatNulRejected, thm := some ``formatNulRejected_refuted
    bug := some "unicodeobj-format-nul-presentation-type" },
  { id := "unicodeobj-format-nul-int-str", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "For every spec that parses to a NUL type, int and str raise Unknown format code."
    source := "the presentation types of Doc/library/string.rst"
    status := .proven, prop := ``FormatNulIntStr, thm := some ``formatNulIntStr_proven },
  { id := "unicodeobj-format-parse-asserts", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "Every parsed spec has one of the four alignments and a sign of NUL, space, + or -, whatever the input."
    source := "assert (format->align <= 127) and assert (format->sign <= 127), unicode_formatter.c:604-605, in sharp form"
    status := .proven, prop := ``ParseAsserts, thm := some ``parseAsserts_proven },
  { id := "unicodeobj-format-str-shape", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "format(s, spec) is s cut to the precision and padded to the width, left, right or centred, with the extra fill going to the right."
    source := "format spec mini-language, Doc/library/string.rst"
    status := .proven, prop := ``StrFormatShape, thm := some ``strFormatShape_proven },
  { id := "unicodeobj-format-int-fast-slow", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "When format_long_internal takes its _PyLong_FormatWriter shortcut, the general path would give the same text, for every int, in all four bases, with or without #."
    source := "invariant: fast path vs general path"
    status := .proven, prop := ``IntFastSlow, thm := some ``intFastSlow_proven },
  { id := "unicodeobj-format-str-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyUnicode_FormatAdvancedWriter", "format_obj", "format_string_internal", "calc_padding",
      "fill_padding", "unknown_presentation_type"]
    statement := "For every str or subclass instance, type name and spec the grammar describes: an empty spec gives the string (exact type) or str(obj), its exception included (subclass); otherwise the spec is read as docParse says, a sign, z, # or '=' is refused with its message, the s type cuts to the precision and pads to the width as documented (no width: no padding), and any other type raises 'Unknown format code' with the type name cut to 200 bytes."
    source := "docs: Doc/library/string.rst, Format Specification Mini-Language; the messages as written"
    status := .proven, prop := ``StrFormatSpecDoc, thm := some ``strFormatSpecDoc_proven
    notes := "format_string_internal is StrInternalDoc, for every spec satisfying SpecInv (what the parser returns, parse_inv). The subclass, type-name and __str__ paths are in the fmt_sub difftest." },
  { id := "unicodeobj-format-parse-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["parse_internal_render_format_spec", "get_integer", "is_alignment_token", "is_sign_element",
      "invalid_thousands_separator_type", "invalid_comma_and_underscore"]
    statement := "For every spec written from the grammar's fields (fill, alignment, sign, z, #, 0, width and precision in decimal digits of any script and any size, the separators after each, doubled separators, and a type or a longer tail), the parser returns the documented fields or the documented refusal: digits above sys.maxsize, both separators, a missing precision, an invalid specifier, and a separator the type does not take, with their messages in the order the parser meets them."
    source := "docs: the format_spec grammar of Doc/library/string.rst; round trip of the parser"
    status := .proven, prop := ``ParseDoc, thm := some ``parseDoc_proven },
  { id := "unicodeobj-format-int-as-str", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "For every int within the 4300-digit limit, fill character, alignment <, > or ^ and width, format(n, fill + align + width + 'd') equals format(str(n), fill + align + width + 's'), the documented padding of str(n)."
    source := "the implementation disagreeing with itself (int and str formatting of the same text)"
    status := .proven, prop := ``IntFormatAsStr, thm := some ``intFormatAsStr_proven
    notes := "Goes through the slow path of format_long_internal (a width is given), calc_number_widths and fill_number; smoke-tested on 3.15.2 with 200k ints including 4000-digit ones. The int rows are covered by unicodeobj-format-int-doc." },
  { id := "unicodeobj-format-int-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_long_internal", "calc_number_widths", "fill_number", "get_locale_info"]
    statement := "For every int, exact or not, and every parsed spec with an integer type: no precision and no z; for c no sign and no #, the character, OverflowError outside a C long and outside range(0x110000); for b, o, x, X, d, n the digits of |n| in the base (upper case for X) after the prefix # adds (0X for X), grouped by 3 for , and _ and by 4 for _ with b, o, x, X, zero padded with the fewest zeros that reach the width under 0=, and padded by the alignment; base 10 keeps the 4300-digit limit; fast path included."
    source := "docs: Doc/library/string.rst, integer presentation types, grouping, width"
    status := .proven, prop := ``IntFormatDoc, thm := some ``intFormatDoc_proven },
  { id := "unicodeobj-format-long-entry", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyLong_FormatAdvancedWriter", "format_obj"]
    statement := "For every int or subclass instance, type name, str(obj) and float(obj) outcome (either can raise) and spec the grammar describes: an empty spec gives str(n) (exact int, 4300-digit limit included) or str(obj) (subclass); an integer type is docInt; a float type formats float(obj), its exception included, as docFloat; any other type raises 'Unknown format code' with the type name."
    source := "docs: empty spec is str(); 'float() is used to convert the integer'; the messages as written"
    status := .proven, prop := ``LongEntryDoc, thm := some ``longEntryDoc_proven },
  { id := "unicodeobj-format-str-errors", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "format(s, t) for every str or subclass, type name and one-character type t that is no mini-language field raises 'Unknown format code ...' with the message written out (in hex outside 33..127); ',' with '_' in either order after the width or the precision, and ',' or '_' with the str type, raise their messages."
    source := "docs: the mini-language's presentation types for str; the messages as written"
    status := .proven, prop := ``StrFormatErrors, thm := some ``strFormatErrors_proven },
  { id := "unicodeobj-format-frac-separator-unchecked", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["parse_internal_render_format_spec"]
    statement := "A separator after the precision is refused for the str type, as the separator after the width is."
    source := "docs: ',' and '_' are 'not supported' for presentation types other than d and the float types; twin: the separator after the width"
    status := .refuted, prop := ``FracSeparatorChecked, thm := some ``fracSeparatorChecked_refuted
    bug := some "unicodeobj-format-frac-separator-unchecked" },
  { id := "unicodeobj-format-group-digits", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyUnicode_InsertThousandsGrouping", "GroupGenerator_init", "GroupGenerator_next",
      "InsertThousandsGrouping_fill"]
    statement := "For every grouping size 0 < g < 127, separator, non-empty digits and min_width, the backward call writes the digits with the separator between groups of g counted from the right, padded with exactly the leading zeros that reach min_width (none if it is reached, and never a leading separator), and returns the text's length."
    source := "docs: 'Inserts a comma every 3 digits', zero padding to the width"
    status := .proven, prop := ``GroupingPlacement, thm := some ``groupingPlacement_proven
    notes := "The bug unicodeobj-format-grouping-width-loop (no size or signal check before the counting loop that precedes a doomed allocation) has no Lean statement: the model has no allocator and no interrupts. Its former refutation bounded the rounds by the digits, which CPython never promises, and was withdrawn." },
  { id := "unicodeobj-format-group-fraction", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyUnicode_InsertThousandsGrouping", "GroupGenerator_init", "GroupGenerator_next",
      "InsertThousandsGrouping_fill"]
    statement := "For every grouping size 0 < g < 127, separator and non-empty fraction, the forward call (min_width the fraction's length) writes the fraction with the separator between groups of g counted from the decimal point."
    source := "docs: the grouping option for the fractional part"
    status := .proven, prop := ``GroupingFraction, thm := some ``groupingFraction_proven },
  { id := "unicodeobj-format-percent-int-fast-slow", pyFile := "Objects/unicode_format.c"
    pyFns := []
    statement := "With no precision, _PyUnicode_FormatLong gives what the fast path _PyLong_FormatWriter writes, for %d, %o and %x, with or without #, for every int."
    source := "invariant: fast path vs general path"
    status := .proven, prop := ``PercentIntFastSlow, thm := some ``percentIntFastSlow_proven },
  { id := "unicodeobj-format-percent-star-width", pyFile := "Objects/unicode_format.c"
    pyFns := []
    statement := "A * width comes out as its size with the left-justify flag if it was negative, and PY_SSIZE_T_MIN, which has no negation, raises OverflowError like a width too big for Py_ssize_t."
    source := "invariant: no signed overflow in C; unicode_format.c:558-573"
    status := .proven, prop := ``StarWidthSpec, thm := some ``starWidthSpec_proven
    notes := "3.14.7 negated PY_SSIZE_T_MIN: python/cpython#151847, fixed by 3.15.2." },
  { id := "unicodeobj-format-parse-number", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "parse_number splits a number into digits, decimal point, fraction and remainder with nothing lost, for every string."
    source := "invariant"
    status := .proven, prop := ``ParseNumberSplit, thm := some ``parseNumberSplit_proven },
  { id := "unicodeobj-format-float-internal", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "For every float and every spec with no separator, format(x, spec) is the buffer of PyOS_double_to_string with the sign the spec asks for and the padding of its width, fill and alignment."
    source := "format spec mini-language, Doc/library/string.rst"
    status := .proven, prop := ``FloatSpecLayout, thm := some ``floatSpecLayout_proven },
  { id := "unicodeobj-format-float-buf", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_float_internal"]
    statement := "For every float and float type, format_float_internal asks PyOS_double_to_string for what the docs give: repr ('r', ADD_DOT_0) for no type and no precision, 'g' with ADD_DOT_0 for no type with a precision, 'g' for n, 'f' of 100x then '%' for %, the type itself otherwise, precision 6 by default, # and z as ALT and NO_NEG_0."
    source := "docs: Doc/library/string.rst, presentation types for float"
    status := .proven, prop := ``FloatBufDoc, thm := some ``floatBufDoc_proven },
  { id := "unicodeobj-format-float-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_float_internal", "calc_number_widths", "fill_number", "parse_number", "get_locale_info",
      "_PyUnicode_InsertThousandsGrouping", "InsertThousandsGrouping_fill", "GroupGenerator_init",
      "GroupGenerator_next"]
    statement := "For every float and every parsed spec with a float type: 'precision too big' above INT_MAX, else the documented PyOS_double_to_string text (which itself raises 'precision too big' past INT_MAX - 1024, the 3.15 guard) laid out as documented: the sign option, the integral digits grouped by 3 from the decimal point with , or _ (none for n), the fraction grouped by 3 from the point with the separator after the precision, the rest as is, zero padded under 0= with the fewest grouped zeros that reach the width, else padded by the alignment; fast path included."
    source := "docs: Doc/library/string.rst, grouping, width, alignment"
    status := .proven, prop := ``FloatFormatDoc, thm := some ``floatFormatDoc_proven },
  { id := "unicodeobj-format-float-entry", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyFloat_FormatAdvancedWriter", "format_obj"]
    statement := "For every float or subclass instance, type name, str(obj) outcome (it can raise) and spec the grammar describes: an empty spec gives str(obj); a float type or none is docFloat; any other type raises 'Unknown format code' with the type name."
    source := "docs: empty spec is str(); the float presentation types"
    status := .proven, prop := ``FloatEntryDoc, thm := some ``floatEntryDoc_proven },
  { id := "unicodeobj-format-parse-all", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "Every string is a format spec cut from left to right, each option taken where it stands if it is there, and parse_internal_render_format_spec reads the cut as documented or refuses it with the first of its messages, specs outside the grammar included ('10<' is the unknown type '<', ',5' is a separator with the type '5', '.3.4' an invalid specifier); that message has the spec character for character, lone surrogates included. The parser with String messages, which the str, int and complex entries use, has the same outcome up to the text of a lone surrogate."
    source := "docs: format specification mini-language; unicode_formatter.c:386-607"
    status := .proven, prop := ``ParseAll, thm := some ``parseAll_proven
    notes := "FormatParseAll.lean: SpecFields.Munch is the cut, munch_total its existence for every string, docParse the reading (the one of unicodeobj-format-parse-doc, which covers the documented grammar). parseFormatSpecC is the parser with messages as code points (CpExc), docParseC its reading, parseFormatSpec_same the link to parseFormatSpec. The parser function is credited by that entry." },
  { id := "unicodeobj-format-float-method", pyFile := "Objects/floatobject.c"
    pyFns := ["float___format___impl"]
    statement := "float.__format__(self, arg) for every LC_NUMERIC locale, float or subclass instance and argument: a non-str is TypeError('__format__() argument must be str, not T'); an empty spec is str(self) (the shortest repr for an exact float, a subclass's own str(), which can raise); any other string is cut and read as documented or refused by the parser, the 'Invalid format specifier' message holding the string code point for code point (a lone surrogate too); a type that is not a float's is 'Unknown format code'; a precision past INT_MAX - 1024 is 'precision too big'; otherwise the text of the digits (shortest that read back, or the value correctly rounded half to even to the digits the type asks for; the IEEE product by 100 for %), as inf, nan, fixed or exponent form, laid out with the sign option, grouping of both parts, zero padding, width, fill and alignment, for n with the locale's strings and grouping. This allows exactly one result for each call."
    source := "docs: Doc/library/string.rst, format specification mini-language and presentation types for float; floatobject.c:1725-1741"
    status := .proven, prop := ``FloatFormatWhole, thm := some ``floatFormatWhole_proven
    notes := "FormatFloatImpl.lean. Mirror float___format__ (clinic/floatobject.c.h:340-355) and float___format___impl over _PyFloat_FormatAdvancedWriterC (unicode_formatter.c:1890-1926), which is formatFloatAdvancedObjL with exception messages as code points (CpExc; advanced_same). The digits are those of Binary64's DoubleToStringText (DtsDigits, dtsText), not a call of the model's PyOS_double_to_string. FormatOutcome is a relation; its uniqueness is part of the statement, so any other function fails it (formatOutcome_pins); wrong_rejected rejects None taken as '', % without the product by 100, n with the C locale, a subclass called float in the messages, and U+FFFD for a lone surrogate in the message. The result is a text: which str object it is, when a subclass's __str__ returns one, is not stated. Scope limit: MemoryError. A literal NUL as the type is read as no type, as CPython does (refuted entry unicodeobj-format-float-nul-type). Checked on 3.15.2: FormatOutcome written again in Python with exact rationals, 40000 calls, no difference; difftest fmt_float_method (UO_SLICE=fltfmt)." },
  { id := "unicodeobj-format-complex-entry", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyComplex_FormatAdvancedWriter", "format_obj"]
    statement := "For every complex or subclass instance, type name, str(obj) outcome (it can raise) and spec the grammar describes: an empty spec gives str(obj); a complex type or none goes to format_complex_internal; any other type raises 'Unknown format code' with the type name."
    source := "docs: empty spec is str(); the complex presentation types"
    status := .proven, prop := ``ComplexEntryDoc, thm := some ``complexEntryDoc_proven },
  { id := "unicodeobj-format-float-fast-slow", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "The fast path of format_float_internal gives what the general path gives, for every float and every spec that takes it."
    source := "invariant: fast path vs slow path"
    status := .proven, prop := ``FloatFastSlowAgree, thm := some ``floatFastSlowAgree_proven },
  { id := "unicodeobj-format-float-width", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "format(x, spec) is at least width characters long, for every float and every spec, separators included."
    source := "format spec docs: width is the minimum total field width"
    status := .proven, prop := ``FloatWidthIsMinimum, thm := some ``floatWidthIsMinimum_proven },
  { id := "unicodeobj-format-int-width", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "format(n, spec) is at least width characters long, for every int and every spec, on the prefix path of '#x' and for the 'c' type."
    source := "format spec docs: width is the minimum total field width"
    status := .proven, prop := ``IntWidthIsMinimum, thm := some ``intWidthIsMinimum_proven },
  { id := "unicodeobj-format-float-grouping", pyFile := "Objects/unicode_formatter.c"
    pyFns := []
    statement := "Adding ',' or '_' to the integer part, the fraction or both changes a float's text only by the separators, including '.3_f', where the integer loop runs with an empty separator."
    source := "invariant: a separator only separates"
    status := .proven, prop := ``FloatGroupingOnlyInserts, thm := some ``floatGroupingOnlyInserts_proven },
  { id := "unicodeobj-format-group-locale", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["GroupGenerator_next", "GroupGenerator_init", "_PyUnicode_InsertThousandsGrouping",
      "InsertThousandsGrouping_fill"]
    statement := "For every grouping string (any bytes), separator, non-empty digits and min_width, the backward call writes the digits grouped as C11 defines localeconv()'s grouping (each byte a group size from the right; 0 or the end repeats the last size; CHAR_MAX and above ends grouping, a byte from 128 up being a negative char on x86-64), padded with the fewest leading zeros (grouped the same way) that reach min_width, and returns the text's length; the forward call writes the fraction grouped the same way from the decimal point."
    source := "docs: 'n' uses the current locale's separators; C11 7.11.2.1 (grouping); unicode_formatter.c:14-51, 57-108, 135-243"
    status := .proven, prop := ``GroupingLocaleDoc, thm := some ``groupingLocaleDoc_proven
    notes := "FormatGroupLocale.lean: docGroupR/docGroupL are the C11 reading (recursion over the grouping bytes, no generator state); zeroGroupedB pads with the least k zeros whose grouping reaches min_width. Witnesses (decide +kernel, each as 3.15.2 prints it under locales built with localedef): \\x03\\x02 gives 12,34,567 and 00,00,12,34,567 at width 15; \\x02\\x7f gives 12345,67 and \\x01\\x7f puts one separator in 10**129; \\x01\\xc8\\x01 on 1 followed by 203 zeros ends grouping after the first group of 1 (a byte >= 128 is negative). Wrong generators rejected: one that never advances (1,234,567 for \\x03\\x02), one that returns 0 (no separator), one that reads bytes unsigned (a second separator on the 204-digit witness), one that takes CHAR_MAX as a size (a second separator in format(10**129, 'n') under \\x01\\x7f, which 3.15.2 prints with one)." },
  { id := "unicodeobj-format-locale-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["get_locale_info", "format_long_internal", "format_float_internal", "calc_number_widths",
      "fill_number"]
    statement := "For every locale (localeconv()'s decimal_point, thousands_sep and grouping as any bytes, the two decoders _Py_GetLocaleconvNumeric uses, as functions that may raise), format(int, spec) and format(float, spec) with type 'n' are the documented layout with the decoded decimal point and separator and the locale's grouping, or the decoding error; every other integer or float type gives the C-locale result whatever the locale."
    source := "docs: 'n' is 'd'/'g' with the current locale's separators; unicode_formatter.c:1021-1081, Python/fileutils.c:2949-3024"
    status := .proven, prop := ``GetLocaleInfoDoc, thm := some ``getLocaleInfoDoc_proven
    notes := "Model FormatLocale.lean: LocaleEnv (the bytes of the three lconv fields, whether setlocale(LC_CTYPE, NULL) is known, whether LC_NUMERIC differs, PyUnicode_DecodeLocale under LC_CTYPE and under the LC_NUMERIC locale), getLocaleconvNumeric (the switch when a field is longer than a byte or its first byte is above 127, RuntimeWarning, decimal point decoded first), getLocaleInfo (all five branches, frac separator, the no_grouping pointer test), and formatLongInternalL/formatFloatInternalL. Docs side FormatLocaleDoc.lean: docLocaleStrings, docIntN, docFloatN (docNumberB with docGroupR). Not modelled: strdup failing (MemoryError). Witnesses FormatLocaleWit.lean (decide +kernel, as 3.15.2 prints them): en_IN-like \\x03\\x02, \\x02\\xc8\\x01, decimal point 'ab' with separator '..', a \\xa0 separator under UTF-8 (UnicodeDecodeError) and under a Latin-1 LC_CTYPE with a UTF-8 LC_NUMERIC locale (still the error: the switch), the same locale in Latin-1 (1\\xa0234\\xa0567), 'd' unaffected. Wrong get_locale_info rejected there: C-locale constants for 'n', grouping by the first size or by 3, one-byte separators, decoding in LC_CTYPE only, decoding errors swallowed or raised for 'd'. An empty decimal point (C11 forbids it; a hand-written LC_NUMERIC file gives it) is mirrored as fill_number does it (fracSource: the buffer's '.' is kept and the last character lost, format(1.25e-85, 'n') is '1.25e-8' on 3.15.2, witness_n_nodp_exp); docFloatLayoutN states it. Not recorded as a bug: the locale breaks the C11 contract. Difftest unicodeobj_diff.py (UO_SLICE=format): fmt_int, fmt_float and fmt_complex run under 160 generated locales (LC_NUMERIC written by hand with any decimal point, separator and grouping bytes, LC_CTYPE UTF-8 or Latin-1, LC_CTYPE the process's, another locale's or the same one), the case carrying localeconv()'s raw fields read with ctypes and PyUnicode_DecodeLocale's outcomes under both LC_CTYPE settings; seeds 1, 2, 3 x 17000, 17000/17000 each." },
  { id := "unicodeobj-format-complex-doc", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_complex_internal"]
    statement := "For every locale, complex and spec with a complex presentation type or none: the errors in order (precision too big, zero padding, '=', then PyOS_double_to_string's 'precision too big' past INT_MAX - 1024); each part formatted with the documented type and precision (none: repr, or 'g' with a precision and no '.0'; 'n' is 'g'), laid out as a float with no width (the locale's strings and grouping for 'n'); the real part left out when there is no type and it is +0.0, parentheses round the rest otherwise when there is no type; '+' forced on the imaginary part unless the real one is left out; 'j'; the fill and alignment round the whole."
    source := "docs: complex presentation types (Doc/library/string.rst); unicode_formatter.c:1529-1772"
    status := .proven, prop := ``ComplexFormatDoc, thm := some ``complexFormatDoc_proven
    notes := "Model FormatLocale.lean formatComplexInternalL (complexTypePrec for :1609-1628, complexLayoutL for :1659-1763, get_locale_info once, after both dtoa calls). Docs side FormatComplexDoc.lean docComplex. Witnesses FormatLocaleWit.lean (decide +kernel, each as 3.15.2 prints it): format(2j, ' ') is ' 2j'; complex(1, 2) '.3' is '(1+2j)'; complex(-0.0, 2) '<' is '(-0+2j)' and complex(0, -2) '<' is '-2j'; '*^12' is '***(1+2j)***'; complex(1, -0.0) '>20.3'; '+' is '(+1+2j)'; '#' is '(1.+2.j)'; ',.2f' has no parentheses; 'z' on (-0.0-0.0j) is '(0+0j)'; '0=10' names zero padding first; 'n' under \\x03\\x02 is '12,34,567-0.5j', under 'ab'/'..' '1..23..4ab5+1e+07j', and a \\xa0 separator raises. Wrong bodies rejected: '+' forced when the real part is skipped, a float's '.0' added, the real part skipped for -0.0, padding inside the parentheses, '=' checked first, parentheses with a type, a uniform grouping for 'n'. Difftest unicodeobj_diff.py (UO_SLICE=format): fmt_int, fmt_float and fmt_complex run under 160 generated locales (LC_NUMERIC written by hand with any decimal point, separator and grouping bytes, LC_CTYPE UTF-8 or Latin-1, LC_CTYPE the process's, another locale's or the same one), the case carrying localeconv()'s raw fields read with ctypes and PyUnicode_DecodeLocale's outcomes under both LC_CTYPE settings; seeds 1, 2, 3 x 17000, 17000/17000 each." },
  { id := "unicodeobj-format-complex-internal", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_complex_internal"]
    statement := "With a presentation type, format(z, spec) is format(z.real, spec) + format(z.imag, '+' + spec) + 'j' with the padding of the spec."
    source := "format spec mini-language, Doc/library/string.rst"
    status := .proven, prop := ``ComplexPartsCompose, thm := some ``complexPartsCompose_proven },
  { id := "unicodeobj-format-complex-repr", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_complex_internal"]
    statement := "A spec with no type, precision or option gives str(z): format_complex_internal and complex_repr drop the real part and add the parentheses under the same rule, for every complex, nan and -0.0 included."
    source := "format() docs; invariant: format vs repr"
    status := .proven, prop := ``ComplexOmittedTypeIsRepr, thm := some ``complexOmittedTypeIsRepr_proven },
  { id := "unicodeobj-format-complex-width", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_complex_internal"]
    statement := "format(z, spec) is at least width characters long, for every complex and every spec."
    source := "format spec docs: width is the minimum total field width"
    status := .proven, prop := ``ComplexWidthIsMinimum, thm := some ``complexWidthIsMinimum_proven },
  { id := "unicodeobj-format-float-complex-errors", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_float_internal", "format_complex_internal", "_PyFloat_FormatAdvancedWriter",
      "_PyComplex_FormatAdvancedWriter"]
    statement := "For every float and complex: a precision above INT_MAX raises 'precision too big'; for complex, then zero padding and then '=' alignment raise their messages; and a one-character spec whose character is no mini-language field, no float (or complex) type and not NUL raises 'Unknown format code ...'."
    source := "unicode_formatter.c:1403-1406, 1576-1595, 1907-1924, 1946-1962; the documented float and complex presentation types"
    status := .proven, prop := ``FloatComplexErrors, thm := some ``floatComplexErrors_proven
    notes := "Checked on 3.15.2 for every code point below 0x3000 on 1.5 and nan, real and complex, and the checks on inf, nan, -0.0 and 1e300." },
  { id := "unicodeobj-format-dts-precision-guard", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["format_float_internal", "format_complex_internal"]
    statement := "For every precision past INT_MAX - 1024, every value and every spec, format of a float (C locale, and under every locale, so 'n' too) raises ValueError('precision too big'), and so does format of a complex once its zero-padding and '=' checks pass: above INT_MAX by the caller's guard, from INT_MAX - 1023 to INT_MAX by PyOS_double_to_string's."
    source := "unicode_formatter.c:1403-1406, 1446-1449, 1576-1580, 1633-1640; Python/pystrtod.c:411, 1246-1251 (new in 3.15)"
    status := .proven, prop := ``DtsPrecisionGuard, thm := some ``dtsPrecisionGuard_proven
    notes := "FormatDtsGuard.lean. Model: doubleToString (FormatNumber.lean) is Binary64.PyOS_double_to_string_checked, the guard before the format code; docs side docDts (FormatFloatDoc.lean) states it apart, used by docFloatBuf and docComplex. Wrong functions rejected (noGuard_rejected): 3.14.7's bodies with the unguarded call (formatFloatInternal314, formatComplexInternal314) give digits or fuel for format(0.0, '.2147483000g') and format(0j, '.2147483000g'), never 'precision too big', which 3.15.2 raises. Checked on 3.15.2: precisions 2147482624, 2147482625, 2147483647 raise for float types e E f F g G n % and none, complex types and none, and int with a float type; '0.2147482624f' on a complex names zero padding first." },
  { id := "unicodeobj-format-percent-dts-guard", pyFile := "Objects/unicode_format.c"
    pyFns := ["formatfloat"]
    statement := "A %e, %f or %g directive of a float with a precision past INT_MAX - 1024 raises ValueError('precision too big')."
    source := "unicode_format.c:152-154; Python/pystrtod.c:1246-1251 (new in 3.15)"
    status := .proven, prop := ``PercentDtsPrecisionGuard, thm := some ``percentDtsPrecisionGuard_proven
    notes := "formatFloatPct calls doubleToString, the guarded PyOS_double_to_string. Wrong function rejected (noGuard_rejected): 3.14.7's unguarded formatFloatPct314 never raises it for '%.2147483000g' % 0.0, which 3.15.2 does. The parser's own limit is INT_MAX ('precision too big at position 0' from 2147483648)." },
  { id := "unicodeobj-format-float-nul-type", pyFile := "Objects/unicode_formatter.c"
    pyFns := ["_PyFloat_FormatAdvancedWriter", "_PyComplex_FormatAdvancedWriter"]
    statement := "float and complex reject a NUL presentation type as int and str do."
    source := "twin: int and str raise for format(x, '\\x00'); the documented presentation types"
    status := .refuted, prop := ``NulTypeRejected, thm := some ``nulTypeRejected_refuted
    bug := some "unicodeobj-format-nul-type" },
  { id := "unicodeobj-format-percent-float-errors", pyFile := "Objects/unicode_format.c"
    pyFns := ["formatfloat"]
    statement := "A %e, %f or %g directive of None, a str or a dict raises TypeError naming the conversion, the argument and its type, and an int too large for a double keeps its OverflowError."
    source := "unicode_format.c:136-144; invariant: exact error messages"
    status := .proven, prop := ``PercentFloatErrors, thm := some ``percentFloatErrors_proven },
  { id := "unicodeobj-format-percent-float", pyFile := "Objects/unicode_format.c"
    pyFns := ["formatfloat"]
    statement := "A %e, %f or %g directive gives the text of format() with the matching spec, for every float, flag, width and precision: unicode_format_arg_output and calc_number_widths agree on the layout."
    source := "invariant: % vs format"
    status := .proven, prop := ``PercentFloatMatchesFormat, thm := some ``percentFloatMatchesFormat_proven },
  { id := "unicodeobj-format-str-builtin", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["do_string_format", "build_string", "do_markup", "output_markup", "MarkupIterator_next", "parse_field", "field_name_split", "AutoNumber_Init"]
    statement := "'{0:spec}'.format(x) is format(x, spec), for every object and every spec with no braces."
    source := "Doc/library/string.rst: a replacement field calls format()"
    status := .proven, prop := ``FormatFieldIsBuiltin, thm := some ``formatFieldIsBuiltin_proven },
  { id := "unicodeobj-format-str-render-field", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["render_field"]
    statement := "render_field, which skips the __format__ lookup for the exact types, gives what format(obj, spec) gives, for every object and spec."
    source := "invariant: fast path vs generic path"
    status := .proven, prop := ``RenderFieldIsFormat, thm := some ``renderFieldIsFormat_proven },
  { id := "unicodeobj-format-str-autonumber", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["field_name_split"]
    statement := "field_name_split with an auto_number, for every field name and state: the name is cut at the first . or [; more digits than Py_ssize_t holds are ValueError('Too many decimal digits in format string') first, whatever the state; a first part of decimal digits is that index, is refused with 'cannot switch from automatic field numbering to manual field specification' once numbering is automatic, and otherwise makes it manual without moving the counter; an empty first part is refused with 'cannot switch from manual field specification to automatic field numbering' once numbering is manual, and otherwise takes the counter's number, makes numbering automatic and moves the counter by one, for every number below INT_MAX; any other first part has no index and leaves the state alone."
    source := "Doc/library/string.rst: auto-numbering; unicode_format.h:321-389"
    status := .proven, prop := ``FieldNameSplitBody, thm := some ``fieldNameSplitBody_proven
    notes := "Stated limit: an_field_number is a C int (:32), so the counter is stated for numbers below INT_MAX; at INT_MAX the ++ of :385 leaves int, the model gives no Python outcome (anOverflow) and nothing is claimed. The NULL auto_number of _string is unicodeobj-format-str-field-name-split. FieldNameSplitIs.unique: nothing else satisfies the statement below the limit. Wrong functions rejected in Lean (FormatStrGrammarWrong.lean): the counter moved before it is read, or never; no refusal; the two texts swapped; a name starting manual numbering; the refusal before Too many decimal digits." },
  { id := "unicodeobj-format-str-parse-field", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["parse_field"]
    statement := "parse_field on every text after a {: with name a field name ([...] skipped whole, no other {, }, : or !) and spec a text with balanced braces, 'name}', 'name:spec}', 'name!c}' and 'name!c:spec}' give that name, spec (or none), conversion c (NUL is the same as none) and needs-expanding exactly when the spec has a {, and leave what follows the }. Every other text is a ValueError: 'unexpected '{' in field name' for 'name{', leaving what follows; 'expected '}' before end of string' when it ends in the name or an open [; 'end of string while looking for conversion specifier' after 'name!'; 'expected ':' after conversion specifier' for 'name!cd', leaving what follows d; 'unmatched '{' in format spec' when it ends after 'name!c' or in the spec."
    source := "Doc/library/string.rst: format string syntax (replacement_field); unicode_format.h:555-650"
    status := .proven, prop := ``ParseFieldBody, thm := some ``parseFieldBody_proven
    notes := "FieldIs is the grammar as a relation, apart from the scanners; fieldIs_total: every text has a result. ParseFieldIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (FormatStrGrammarWrong.lean): the spec lost after a conversion, the name cut, the conversion lost before a spec, never expanding, a : inside [...] ending the name, the first } ending a nested spec, the texts swapped, a name with no end accepted, nothing left after an error." },
  { id := "unicodeobj-format-str-markup-next", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["MarkupIterator_next"]
    statement := "MarkupIterator_next on every unread text: the end exactly when it is empty; a text with no brace is one literal; else, with lit the text before the first brace, a doubled brace gives lit and one brace, no field, and leaves what follows both; a } not followed by } is ValueError('Single '}' encountered in format string') and leaves what follows it; a { at the end is ValueError('Single '{' encountered in format string'); any other { gives lit and the field parse_field reads after it, or its exception, and leaves what parse_field leaves."
    source := "Doc/library/string.rst: format string syntax; unicode_format.h:676-761"
    status := .proven, prop := ``MarkupNextBody, thm := some ``markupNextBody_proven
    notes := "MarkupIs is the grammar as a relation (its field case is FieldIs of unicodeobj-format-str-parse-field); markupIs_total: every text has a result. The second conjunct: str.format's own calls (markupNext) give the same. MarkupNextIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (FormatStrGrammarWrong.lean): the literal before a field dropped, what follows a field dropped, a doubled brace kept double, a lone } taken as text, a final { with the text of an unclosed field, no end." },
  { id := "unicodeobj-format-str-get-integer", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["get_integer"]
    statement := "A field index in any script of decimal digits is read without wrapping: its value if it fits Py_ssize_t, otherwise ValueError."
    source := "invariant: no silent wraparound"
    status := .proven, prop := ``GetIntegerNoWrap, thm := some ``getIntegerNoWrap_proven },
  { id := "unicodeobj-format-str-conversion-rejected", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := []
    statement := "Every conversion character but r, s, a and NUL is refused with its exact error, for every object."
    source := "Doc/library/string.rst: conversion"
    status := .proven, prop := ``ConversionRejected, thm := some ``conversionRejected_proven },
  { id := "unicodeobj-format-nul-conversion", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["parse_field", "output_markup"]
    statement := "Every conversion character but r, s and a is refused."
    source := "Doc/library/string.rst: conversion"
    status := .refuted, prop := ``ConversionChecked, thm := some ``conversionChecked_refuted
    bug := some "unicodeobj-format-nul-conversion" },
  { id := "unicodeobj-format-str-escape", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["MarkupIterator_next", "do_markup"]
    statement := "Doubling every brace of any string and formatting gives the string back, whatever the arguments."
    source := "Doc/library/string.rst: {{ and }}"
    status := .proven, prop := ``BraceEscapeRoundTrip, thm := some ``braceEscapeRoundTrip_proven },
  { id := "unicodeobj-format-str-format-map", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := []
    statement := "format_map refuses a positional field, for every field name, mapping and state, before the mapping is touched."
    source := "str.format_map docs; invariant: no positional arguments"
    status := .proven, prop := ``FormatMapNoPositional, thm := some ``formatMapNoPositional_proven },
  { id := "unicodeobj-format-str-parser-accepts", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["MarkupIterator_next"]
    statement := "Whatever str.format accepts, _string.formatter_parser accepts."
    source := "invariant: string.Formatter vs str.format"
    status := .proven, prop := ``FormatterParserAccepts, thm := some ``formatterParserAccepts_proven },
  { id := "unicodeobj-format-str-parser-reads", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["SubString_new_object", "SubString_new_object_or_empty"]
    statement := "formatter_parser reports a field's name and spec, gives None in all three places for plain text, and refuses anything but a str."
    source := "string.Formatter.parse docs"
    status := .proven, prop := ``FormatterParserReads, thm := some ``formatterParserReads_proven },
  { id := "unicodeobj-format-str-field-name", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := []
    statement := "formatter_field_name_split reads back every chain of attributes and non-numeric items."
    source := "invariant: round trip"
    status := .proven, prop := ``FieldNameRoundTrip, thm := some ``fieldNameRoundTrip_proven },
  { id := "unicodeobj-format-str-nested-spec", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["output_markup", "build_string"]
    statement := "A nested field's text is the spec and is not parsed again: '{0:{1}}'.format(x, spec) is format(x, spec), for every object and every string."
    source := "Doc/library/string.rst: nested replacement fields"
    status := .proven, prop := ``NestedSpecExpands, thm := some ``nestedSpecExpands_proven },
  { id := "unicodeobj-format-str-nested-auto", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["output_markup", "field_name_split"]
    statement := "A nested field shares the outer numbering, and the outer field numbers first: '{:{}}'.format(x, spec) is format(x, spec)."
    source := "Doc/library/string.rst: auto-numbering"
    status := .proven, prop := ``NestedAutoNumbering, thm := some ``nestedAutoNumbering_proven },
  { id := "unicodeobj-format-str-recursion-limit", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["build_string", "output_markup"]
    statement := "'{0:{1:{2}}}' raises 'Max string recursion exceeded', for every object, before anything is rendered."
    source := "PEP 3101; do_string_format comment"
    status := .proven, prop := ``RecursionLimit, thm := some ``recursionLimit_proven },
  { id := "unicodeobj-format-str-many-fields", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["do_markup", "MarkupIterator_next", "field_name_split"]
    statement := "'{}{}...' is the concatenation of each object formatted with an empty spec, in order, and the first failure is the exception, for every list of at most INT_MAX objects (the field number is a C int)."
    source := "Doc/library/string.rst: auto-numbering"
    status := .proven, prop := ``AutoFieldsConcat, thm := some ``autoFieldsConcat_proven },
  { id := "unicodeobj-format-percent-getnextarg", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_getnextarg"]
    statement := "For every tuple, position and caller, getnextarg hands out the next item and then raises 'not enough arguments for format string (got N)' with N the tuple's length; a lone argument (or a %(key) value) is handed out once, to a conversion only, and a * or a second conversion gets '(got 1)'."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting; unicode_format.c:97-114"
    status := .proven, prop := ``PercentNextArgSpec, thm := some ``percentNextArgSpec_proven
    notes := "Wrong functions rejected on 3.15.2 values (wrongNextArg_rejected): off-by-one None, * taking a lone argument, the index in the message, items from the end." },
  { id := "unicodeobj-format-percent-formatlong", pyFile := "Objects/unicode_format.c"
    pyFns := ["_PyUnicode_FormatLong"]
    statement := "For every int, # flag, precision and conversion d i u o x X, _PyUnicode_FormatLong gives the sign, the 0o/0x/0X marker with #, zeros up to the precision and the Nat.toDigits digits (upper case for X); it raises 'precision too large' past INT_MAX-3, the int/str digit-limit ValueError for a long decimal, and 'string too large in _PyUnicode_FormatLong' past INT_MAX characters."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting (conversion table, notes 1-2)"
    status := .proven, prop := ``PercentFormatLongSpec, thm := some ``percentFormatLongSpec_proven
    notes := "Wrong functions rejected (wrongFormatLong_rejected): sign counted in the precision, 0x for %#X, C's bare 0 for %#o, zeros before the marker." },
  { id := "unicodeobj-format-percent-mainformatlong", pyFile := "Objects/unicode_format.c"
    pyFns := ["mainformatlong"]
    statement := "For every object (int, bool, float, str, None, class instances with fallible __index__/__int__/__float__) and integer conversion: a non-number gets '%x requires an integer' / '%d requires a real number', operator.index (o x X) or int() (d i u) runs, a TypeError of it becomes the conversion's own and any other exception passes through, and the text is _PyUnicode_FormatLong's, except an exact int with no width, precision, + or space and not %X, written at once by the fast path."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting; invariant: fast path vs general path"
    status := .proven, prop := ``PercentIntConvSpec, thm := some ``percentIntConvSpec_proven
    notes := "Wrong functions rejected (wrongMainLong_rejected): int() for %x, the callback's own TypeError, every error rewritten (NaN's ValueError), + dropped on the fast path." },
  { id := "unicodeobj-format-percent-formatchar", pyFile := "Objects/unicode_format.c"
    pyFns := ["formatchar"]
    statement := "For every object, %c of a str (or subclass) of length 1 gives its character and any other length a TypeError naming it, checked first; any other object goes through operator.index, whose TypeError becomes %c's own and whose other exceptions pass through, and the value must be in range(0x110000), else OverflowError."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting ('c' conversion)"
    status := .proven, prop := ``PercentCharSpec, thm := some ``percentCharSpec_proven
    notes := "Wrong functions rejected (wrongChar_rejected): no upper bound, int() for floats, __index__ before the str check, __index__'s own TypeError." },
  { id := "unicodeobj-format-percent-arg-format", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_arg_format"]
    statement := "For every context, conversion and object, unicode_format_arg_format takes the next argument and dispatches: s r a give str()/repr()/ascii() for the output step, except an exact int with no width or precision, written at once as str(n) whatever the # flag; d i u o x X are mainformatlong; e E f F g G formatfloat, written at once with no width, precision, + or space; c formatchar, at once with no width or precision; anything else 'unsupported format' after the argument was taken."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting; invariant: the int fast path writes str(n)"
    status := .proven, prop := ``PercentArgFormatSpec, thm := some ``percentArgFormatSpec_proven
    notes := "Wrong functions rejected (wrongArgFormat_rejected): str() for %r, the fast path taking a bool, repr() for %a, the conversion's position in the message, # honoured on the fast path." },
  { id := "unicodeobj-format-percent-arg-output", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_arg_output"]
    statement := "For every converted text, flag set, width and precision the parser leaves (-1 or more) and writer position, unicode_format_arg_output writes the documented field (s r a cut to the precision; a number's sign, then the #-marker, then zeros for 0 or spaces before the sign, or spaces on the right for -), and raises MemoryError exactly when the writer cannot take that many characters."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting (flag table)"
    status := .proven, prop := ``PercentOutputSpec, thm := some ``percentOutputSpec_proven
    notes := "Preconditions: a text marked as a number is never from s r a (unicode_format_arg_format), and with # and o x X it starts with 0 and the conversion after the sign (the assertions at :916-917 and :946-947). Wrong functions rejected (wrongOut_rejected, out_memory): zeros before the sign, zeros on the right for -0, precision cutting %c, the marker after the zeros, no writer check." },
  { id := "unicodeobj-format-percent-str-bytes-field", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_arg_output"]
    statement := "For every converted number, flag set and width, the field str % writes (unicode_format_arg_output) equals the field bytes % writes (_PyBytes_FormatEx, bytesobject.c:1041-1123)."
    source := "invariant: str vs bytes"
    status := .proven, prop := ``PercentFieldStrBytes, thm := some ``percentFieldStrBytes_proven
    notes := "Checked on 3.15.2: (fmt % v).encode() == fmt.encode() % v for 165760 int/float/flag/width/precision combinations." },
  { id := "unicodeobj-format-percent-no-directive", pyFile := "Objects/unicode_format.c"
    pyFns := []
    statement := "A format with no % (shorter than 2**47, the stated writer limit) gives itself for an empty tuple, and raises 'not all arguments converted' for a non-empty one."
    source := "printf-style formatting, Doc/library/stdtypes.rst"
    status := .proven, prop := ``PercentNoDirective, thm := some ``percentNoDirective_proven },
  { id := "unicodeobj-format-percent-arg-parse", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_arg_parse"]
    statement := "For every context, position and text after a %, unicode_format_arg_parse ends the directive where dirSyn says from the text alone (the key up to the first ) at which the parentheses opened since the ( are balanced, the flag run, * or digits, . with * digits or nothing, one h l L, the conversion character) and gives it the meaning dirEval says, errors included and in order: 'format requires a mapping', 'stray % or incomplete format key', the mapping lookup, 'format requires a parenthesised mapping key', digits past PY_SSIZE_T_MAX (width) or INT_MAX (precision), * with a key, a * that is not an int or does not fit (width: Py_ssize_t other than PY_SSIZE_T_MIN, its size with - set when negative; precision: a C int, 0 when negative), and 'stray %' when the format ends first. The model's fuel (characters left + 1) is always enough."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting (the order of the parts); unicode_format.c:464-671"
    status := .proven, prop := ``PercentArgParseSpec, thm := some ``percentArgParseSpec_proven
    notes := "Wrong functions rejected on 3.15.2 values (wrongArgParse_rejected, argParse_cpython): key to the first ), precision bounded by PY_SSIZE_T_MAX, 0 not a flag, h/l/L not skipped, a negative * precision refused, a dict given as the one argument refused as not a mapping ('%(a)s' % {'a': 1} is '1'). Entry state: arg->ch at :981, flags/width/prec/sign/fmtstart/key at :989-994." },
  { id := "unicodeobj-format-percent-arg", pyFile := "Objects/unicode_format.c"
    pyFns := ["unicode_format_arg"]
    statement := "For every format length, writer position, text after a % and context, unicode_format_arg writes one % for %%, through the writer check; otherwise it reads the directive as dirSyn/dirEval say (% at its position), converts it with unicode_format_arg_format at the position of the conversion character, writes what the conversion wrote itself through the writer check for exactly its characters and the rest through unicode_format_arg_output, then raises 'not all arguments converted' for mapping arguments with an argument left, and hands on the context."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting; unicode_format.c:975-1027"
    status := .proven, prop := ``PercentArgSpec, thm := some ``percentArgSpec_proven
    notes := "Wrong functions rejected on 3.15.2 values (wrongArg_rejected, formatArg_cpython): no %% case, the % position one too far, the conversion character reported at the %, the context not handed on, the mapping check of :1015-1020 with <= (so '%s' % {}, '{}' on 3.15.2, would raise). The check itself cannot fire with the contexts PyUnicode_Format makes (arglen -1 or -3), so no input of str % rejects its absence; PercentArgSpec states it for every context." },
  { id := "unicodeobj-format-percent-format", pyFile := "Objects/unicode_format.c"
    pyFns := ["PyUnicode_Format"]
    statement := "For every format and arguments, str % args is docPercentFormat: the format cut into literal runs, %% and directives (where each ends from the text alone), run in order, each literal run through one writer check; a tuple or tuple subclass hands out its items (%T naming the subclass), a mapping that is neither tuple nor str is looked up by %(key), anything else is one argument; at the end an argument left over raises 'not all arguments converted during string formatting (required N, got M)', a lone argument counting as one, unless the arguments are a mapping. A dict given as the arguments is a mapping whether or not a key is used ('' % {} is ''); the arguments satisfy the encoding invariant noLoneDict (a dict is FArgs.dict, never a lone FObj.mapping, which carries only a repr), a hypothesis pyUnicodeFormat itself requires."
    source := "Doc/library/stdtypes.rst, printf-style String Formatting; unicode_format.c:1031-1114"
    status := .proven, prop := ``PercentFormatSpec, thm := some ``percentFormatSpec_proven
    notes := "Wrong functions rejected on 3.15.2 values (wrongFormat_rejected, format_cpython): the final counts as stored, a mapping not exempt, a str taken as a mapping, only an exact tuple handing out items, a dict given as the one argument not a mapping ('' % {} raising). format_dict_cpython: dicts, a dict subclass, a list and a class with __getitem__ as args, a dict as an item and as a value, each checked on 3.15.2." },
  { id := "unicodeobj-format-str-twin", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["get_field_object", "autonumber_state_error", "getattr", "getitem_sequence", "getitem_idx", "getitem_str", "do_conversion", "do_string_format", "build_string", "do_markup", "output_markup", "field_name_split", "FieldNameIterator_next"]
    statement := "The walk of a field name's rest in get_field_object (getattr, getitem_sequence or getitem_idx by PySequence_Check, getitem_str) is Formatter.get_field's walk (getattr, obj[i], obj[name]) for every object, rest and fuel; and for every format string with at most INT_MAX '{' (every automatic field takes one, and the number of the next automatic field is a C int), every positional tuple and every keyword dict over the modelled objects (ints, floats, strs, tuples, dicts and user classes whose __format__, __str__, __repr__, __getattr__ and __getitem__ may raise or return anything), str.format(s, *args, **kwargs) is exactly (same text or same exception) CWorded().format(s, *args, **kwargs), the subclass of string.Formatter that changes only three things the C way: get_value raises IndexError('Replacement index N out of range for positional args tuple') for an int key >= len(args) (the top-level lookup only; nested [N] lookups compare exactly), convert_field raises 'Unknown conversion specifier ' + the character if 32 < c < 127 else '\\x%x' % c, and _vformat raises 'Max string recursion exceeded' at depth 0 when the spec holds a '{'."
    source := "invariant: C vs Python twin (Doc/library/string.rst:88-92, Formatter uses the same implementation as str.format); unicode_format.h:86-486, 766-791; Lib/string/__init__.py:206-323"
    status := .proven, prop := ``FormatterTwin, thm := some ``formatterTwin_proven
    notes := "Simulation proof (FormatStrTwin.lean): do_markup over MarkupIterator_next against Formatter._vformat's loop over formatter_parser, field by field (field_twin: field_name_split's numbering with autonumber_state_error against _vformat's auto_arg_index, the lookup in args (C's own check against CWorded.get_value) or kwargs, then the walk, exact by walk_eq; conv_twin: do_conversion against CWorded.convert_field, whose message convMsgC is written from the C format, unknownConversion_eq), then the nested spec one level down; at depth 0 both raise exactly when the spec holds a '{'. The Python side is TextLibs.StringMod (string.Formatter) with the three overrides, independent of the C model except that both read the format string through MarkupIterator_next, as Formatter really does. The exact statement (the CWorded class in FormatStrTwin.lean) was run on python3 3.15.2 against str.format: seeds 36, 37, 38 x 17000 difftest-generated format strings and arguments, 17000/17000 each (plain Formatter differs on about 3800 of each). Wrong functions rejected on 3.15.2 values (FormatStrWit.lean, decide +kernel), besides the exact theorem: autonumber_state_error with no check / the two messages swapped / an error for manual after manual (wit_autonumber); getattr returning the object / looking up an item / always raising (wit_getattr); getitem_sequence returning the object / off by one / unchecked / a nested tuple's IndexError reworded as the args tuple's ('{0[5]}', '{0[5][0]}', '{a[5]}' give 'tuple index out of range', wit_getitem_sequence); getitem_idx through PySequence_GetItem for a dict / with a str key / for any object (wit_getitem_idx); getitem_str with an int key / a missing key ignored / str indices accepted (wit_getitem_str); get_field_object with the tuple's IndexError / the rewrite applied to a nested lookup / names looked up without keywords / the walk dropped / a recursion error at a third field ('{}{}{}' is '123') (wit_get_field_object); do_conversion with !r as !s / !a as !r / the character raw / the %c range 32 <= c or c <= 127 / %X or padded hex (31, 32, 33, 126, 127, 128, 0xff, 0x100, 0x10ffff: wit_do_conversion_bounds). Difftest unicodeobj_diff.py UO_SLICE=strformat seeds 36, 37, 38 x 17000." },
  { id := "unicodeobj-format-str-twin-nested", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["parse_field", "output_markup", "build_string"]
    statement := "str.format agrees exactly with the subclass of string.Formatter that rewords only the two messages of unicodeobj-format-str-twin (top-level args IndexError, unknown conversion), with Formatter's own _vformat, on every format string, nested specs included."
    source := "invariant: C vs Python twin (Doc/library/string.rst:88-92)"
    status := .refuted, prop := ``FormatterTwinNested, thm := some ``formatterTwinNested_refuted
    bug := some "unicodeobj-strformat-nested-escape-depth"
    notes := "'{0:{1:{{}}}}'.format(u, u): C raises 'Max string recursion exceeded' (any '{' in a spec, the escape '{{' included, asks for expansion, and build_string at depth 0 raises), Formatter (with or without the two rewordings, which this string does not reach) returns u's format of the spec '{}'. The twin entry states the exact difference: depth 0 with a '{'. Likely accepted (the docs forbid deeper nesting)." },
  { id := "unicodeobj-format-str-field-name-split", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["field_name_split", "_FieldNameIterator_attr", "_FieldNameIterator_item", "FieldNameIterator_next", "fieldnameiter_next", "formatter_field_name_split"]
    statement := "For every object and every string, _string.formatter_field_name_split and its iterator follow the field-name grammar arg_name ('.' attribute | '[' index ']')*: a non-str raises 'expected str, got T'; the first part is an int when it is decimal digits (ValueError past Py_ssize_t), else the str; the rest is read lazily, one next() per token, each (True, name), (False, int), (False, str) or the token's ValueError ('Empty attribute in format string', \"Missing ']' in format string\", \"Only '.' or '[' may follow ']' in format field specifier\", 'Too many decimal digits in format string'), going on after an error from where C stopped, then StopIteration for ever; and get_field_object's walk reads the same steps."
    source := "Doc/library/string.rst: format string syntax (field_name grammar); unicode_format.h:213-311, 1155-1194, 1239-1284"
    status := .proven, prop := ``FieldNameSplitSpec, thm := some ``fieldNameSplitSpec_proven
    notes := "The grammar is a separate token type (FormatStrName.lean: NTok, renderToks, lexToks) with its own outcomes (NTok.outcome, firstOutcome); every string is shown to be a first part plus rendered tokens. Wrong functions rejected on 3.15.2 values (wit_field_name_split): an eager split raising at once ('a.' returns ('a', it), the error comes from next()), item keys always str ('[1]' gives (False, 1)), an empty attribute accepted, a missing ']' accepted, a non-str accepted, StopIteration not repeated. Difftest fmt_fieldsplit_next (UO_SLICE=strformat, seeds 1-3 x 17000)." },
  { id := "unicodeobj-format-str-format-map-twin", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["do_string_format_map", "get_field_object"]
    statement := "For every format string and every mapping (any function of the keys asked so far, so __getitem__, __missing__ and their exceptions included), s.format_map(m) gives what s.format(**m) gives with an empty positional tuple, except that a positional field ('{}', '{0}') raises ValueError('Format string contains positional fields') where format() raises its IndexError; and for every mapping and every rest t, '{}' + t and '{0}' + t raise that ValueError."
    source := "str.format_map docstring and Doc/whatsnew/3.2.rst:454-480 (format(**mapping) with the mapping used directly); unicode_format.h:958-962, 434-443"
    status := .proven, prop := ``FormatMapSpec, thm := some ``formatMapSpec_proven
    notes := "Wrong functions rejected: format() with an empty tuple (IndexError for '{0}' and '{}') by the second conjunct for every mapping and rest, and on 3.15.2 values (wit_format_map); positional fields read from the mapping, the mapping ignored ('{a}' with a=1 is '1', '{b}' raises KeyError 'b'). Difftest fmt_format_map2: dict subclasses with __missing__, non-mappings." },
  { id := "unicodeobj-format-str-parser-iter", pyFile := "Objects/stringlib/unicode_format.h"
    pyFns := ["formatteriter_next", "formatter_parser"]
    statement := "_string.formatter_parser(o) raises 'expected str, got T' for every non-str; for a str, a for loop over the iterator gives, for every string, exactly the items (literal, field name or None, spec ('' for a field with none) or None, conversion or None) of the parser str.format runs, stopping at the same exception; and for every input, a next() that raises leaves the input where ResumeSpec says from the text alone: nothing for the errors found at the end; after the '}' for Single '}'; after the second '{' (literal without braces, a well-formed field name before it) for unexpected '{' in field name; after the character following '!' and the conversion for expected ':' after conversion specifier."
    source := "invariant: the iterator string.Formatter reads against str.format's own parser; unicode_format.h:996-1060, 1103-1123"
    status := .proven, prop := ``FormatterParserSpec, thm := some ``formatterParserSpec_proven
    notes := "Resumption proven for every input (formatteriterNext_resume via parseField_resume: scan_err/scan_ok against the NameOK grammar). Wrong functions rejected by the theorem and on 3.15.2 values (wit_formatter_parser, wit_formatter_parser_resume): StopIteration for ever after an error, nothing left after a parse_field error ('{a{b}c' gives unexpected '{', Single '}', ('c', None, None, None), then StopIteration), resuming at the '{' instead of after it, or after the ':'-check character's successor ('{0!rx}y' gives expected ':', Single '}', ('y', ...)); the escaped brace dropped from the literal ('a{{b' gives 'a{'), None for an empty spec ('{0}' gives ''), a non-str accepted. Difftest fmt_parser_next (UO_SLICE=strformat seeds 36, 37, 38 x 17000)." },
]

end PyLean.UnicodeObj
