import PyLean.Registry
import PyLean.TextLibs.StructMend
import PyLean.TextLibs.CsvMend
import PyLean.TextLibs.TomlMend

/-! Registry entries for the statements of `StructMend.lean` and `CsvMend.lean`. -/

namespace PyLean.TextLibs

open PyLean.Registry

def mendEntries : List Entry := [
  { id := "textlibs-struct-unpack-parts", pyFile := "Modules/_struct.c"
    pyFns := ["nu_float", "nu_float_complex", "nu_double_complex", "bu_float_complex", "bu_double_complex", "lu_float_complex", "lu_double_complex"]
    statement := "One line for each routine, for every buffer of its size and whatever follows it. nu_float gives the double with the value of the single whose bytes these are (little-endian), a signalling NaN made quiet with the rest of its bits kept. A complex routine gives the real part from the first half and the imaginary part from the second: nu_float_complex as nu_float does; bu_float_complex and lu_float_complex two singles in big- and little-endian order, a signalling NaN kept; nu_double_complex and lu_double_complex two doubles in little-endian order, bu_double_complex in big-endian, bit for bit. The value of a single is written out: a normal one moves its exponent field by 896 and its fraction up 29 bits, a subnormal one becomes the normal double, zeros and infinities stay, a NaN keeps sign and fraction."
    source := "Doc/library/struct.rst, codes f, F, D: real part first; Modules/_struct.c:483-488, :499-505, :508-514, :963-974, :977-990, :1295-1306, :1309-1322"
    status := .proven, prop := ``Struct.Mend.UnpackParts, thm := some ``Struct.Mend.unpackParts_proven
    notes := "Limits: x86-64, where the C cast (double)x makes a signalling NaN quiet; lu_float_complex and lu_double_complex are replaced by the native routines at start-up on this build, so only the proof reaches them. Wrong functions refuted (7): f always 0.0, f keeping a signalling NaN, F always 0j, the imaginary part first in both byte orders, the real part twice, >F read as little-endian, the native F for the standard one. Difftest: textlibs_diff.py, struct area (codes f, F, D, Zf, Zd in every byte order, NaN patterns)." },
  { id := "textlibs-struct-pack-parts", pyFile := "Modules/_struct.c"
    pyFns := ["np_double_complex", "bp_float_complex", "bp_double_complex", "lp_float_complex", "lp_double_complex"]
    statement := "One line for each routine, for every object. Its parts: a complex is itself; an object with __complex__ is what that returns; anything else is its float value (float, __float__, __index__) with imaginary part 0.0. If there are none, because a conversion is missing or raises, struct.error('required argument is not a complex'). Otherwise the bytes of the real part and then those of the imaginary part: for np_double_complex and lp_double_complex the 8 bytes of each double little-endian, for bp_double_complex big-endian; for bp_float_complex and lp_float_complex what bp_float and lp_float write for each part, and the exception of the first part that has one (OverflowError past the singles)."
    source := "Doc/library/struct.rst, codes F, D: real part first; Modules/_struct.c:805-818, :1132-1144, :1147-1159, :1458-1471, :1474-1486"
    status := .proven, prop := ``Struct.Mend.PackParts, thm := some ``Struct.Mend.packParts_proven
    notes := "bp_float and lp_float have entries of their own. Limit: lp_float_complex and lp_double_complex are replaced by the native routines at start-up on this build, so only the proof reaches them. Wrong functions refuted (5): the imaginary part first in both byte orders, all bytes reversed, zero bytes for every complex, the exception of __complex__ let through, no OverflowError for the imaginary part. Difftest: textlibs_diff.py, struct area (complex values, floats, ints, objects whose __complex__, __float__ or __index__ returns or raises)." },
  { id := "textlibs-struct-pack-pointer", pyFile := "Modules/_struct.c", pyFns := ["np_void_p"]
    statement := "pack('P', v) for every object: an int, or the int that __index__ returns, from 0 to 2**64 - 1 gives its 8 bytes little-endian, from -2**63 to -1 those of v + 2**64; from 2**64 on OverflowError('Python int too large to convert to C unsigned long'), below -2**63 OverflowError('Python int too large to convert to C long'); an exception of __index__ comes out as it is; an object without __index__ is struct.error('required argument is not an integer')."
    source := "Doc/library/struct.rst, code P; Modules/_struct.c:821-835 with get_pylong (:113-134) and PyLong_AsVoidPtr (Objects/longobject.c)"
    status := .proven, prop := ``Struct.Mend.PackP, thm := some ``Struct.Mend.packP_proven
    notes := "Limit: x86-64 sizes. An __index__ object whose int is out of range raises struct.error from s_pack_internal, not from this function: textlibs-struct-void-p-index-overflow. Wrong functions refuted (4): the low 64 bits of any int, no negative ints, struct.error for whatever __index__ raises, struct.error out of range. Difftest: textlibs_diff.py, struct area (P with boundary ints, __index__ objects and objects that raise)." },
  { id := "textlibs-struct-iter-items", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_iternext"]
    statement := "For it = s.iter_unpack(buf), for every Struct of size above 0 and every buffer whose length is a multiple of it: call k of next(it), from 0, below len(buf) / size gives what s.unpack_from(buf, k * size) gives, and moves the index to (k + 1) * size; every later call is StopIteration, and the first of them lets go of the Struct and the buffer."
    source := "docstring of iter_unpack; Modules/_struct.c:2231-2251"
    status := .proven, prop := ``Struct.Mend.IterItems, thm := some ``Struct.Mend.iterItems_proven
    notes := "Limit: the Struct is not given another format while it is iterated (textlibs-struct-reinit-iter). Wrong functions refuted (4): the first item every time, the items from the end, one item short, starting again after the end. Difftest: textlibs_diff.py, struct area, fns iter_unpack, iter_hint, iter2 (next and __length_hint__ call by call)." },
  { id := "textlibs-csv-parser-steps", pyFile := "Modules/_csv.c", pyFns := ["parse_process_char"]
    statement := "What the parser does with the next character in each of its nine states, for every accepted dialect. After an escape character any character is text, delimiter and quote too, and the end of the item is '\\n'. In quotes only the escape and the quote character are special. After a quote in quotes a second quote is one quote, the delimiter, a newline or the end closes the field, and anything else is text, or with strict csv.Error(\"'D' expected after 'Q'\"). At the start of a field a quote opens quotes, except under QUOTE_NONE where it is text, a space is dropped with skipinitialspace and text without, the delimiter and the end save an empty field. In an unquoted field quotes and spaces are text. After the newline that ended the record only newlines may follow, else csv.Error('new-line character seen in unquoted field ...'). Text beyond field_size_limit is csv.Error('field larger than field limit (N)')."
    source := "Doc/library/csv.rst Dialects and Formatting Parameters; Modules/_csv.c:729-910", status := .proven
    prop := ``Csv.Mend.Steps, thm := some ``Csv.Mend.steps_proven
    notes := "Saving a field is parse_save_field, with entries of its own. The two states inside quotes are stated for dialects that quote; under QUOTE_NONE they are not reached. Characters are code points. Wrong functions refuted (6): keepsEscape, lax, alwaysStrict, noSkip, skipsAll, quoteNone. Difftest: textlibs_diff.py, csv area (every setting at random)." },
  { id := "textlibs-csv-reader-spans", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held", "Reader_iternext"]
    statement := "A quoted field over several items of the iterator: when the next items are a quote and x, then any number of items m1 .. mk, then y, a quote and an optional newline (\\n, \\r or \\r\\n), next(reader) is the one row [x + m1 + .. + mk + y], with nothing put between the items; it has taken exactly these items and line_num has grown by their number. If the input ends before the closing quote, the row is [x + m1 + .. + mk], or with strict csv.Error('unexpected end of data'). The items may hold newlines and delimiters."
    source := "Doc/library/csv.rst reader and line_num; Modules/_csv.c:925-996, :999-1006", status := .proven
    prop := ``Csv.Mend.Spans, thm := some ``Csv.Mend.spans_proven
    notes := "For every accepted dialect except QUOTE_NONE, text without the quote and escape characters, and a field within field_size_limit. line_num is modulo 2^64. Default build: the critical section does nothing. Wrong functions refuted (3): oneLine, addsNewline, dropsRest. Difftest: textlibs_diff.py, csv area (CSV_SPAN=1 for these only)." },
  { id := "textlibs-csv-join-field", pyFile := "Modules/_csv.c", pyFns := ["join_append_data", "join_append"]
    statement := "What is put after the record for a field, for every dialect and quoting style: the delimiter if it is not the first, then the text. The special characters are delimiter, escapechar, quotechar, \\n, \\r and those of lineterminator. Under QUOTE_NONE each gets escapechar before it; otherwise escapechar does, and quotechar with doublequote off, while with doublequote on quotechar is doubled. The field is in quotes if the caller asks for them or, except under QUOTE_NONE, if it holds a special character that is not escaped; so a field with no special character stands as it is. If an escape is needed and there is no escapechar, csv.Error('need to escape, but no escapechar set'). An empty field with a space as delimiter and skipinitialspace is written as two quotes, or is csv.Error under QUOTE_NONE and for None under QUOTE_STRINGS and QUOTE_NOTNULL."
    source := "Doc/library/csv.rst QUOTE_* and Dialect; Modules/_csv.c:1147-1238, :1260-1300", status := .proven
    prop := ``Csv.Mend.Join, thm := some ``Csv.Mend.join_proven
    notes := "Fewer than 2^31 - 1 fields before it (textlibs-csv-num-fields has the rest). Memory errors are not modelled. Wrong functions refuted (4): quotesAll, noEscapeError, escapesQuote, noDelimiter. Difftest: textlibs_diff.py, csv area (writer)." },
  { id := "textlibs-csv-writerow-text", pyFile := "Modules/_csv.c", pyFns := ["csv_writerow_lock_held", "csv_writerow"]
    statement := "writerow(row) for a row of str, for every accepted dialect: write is called once, with the texts of the fields (textlibs-csv-join-field; quotes asked for under every style but QUOTE_MINIMAL and QUOTE_NONE), a delimiter between them, and lineterminator, and writerow returns what write returned. A row of one empty field is two quotes under QUOTE_MINIMAL and csv.Error('single empty field record must be quoted') under QUOTE_NONE. If some field needs an escape and there is no escapechar, csv.Error('need to escape, but no escapechar set'), and write is not called."
    source := "Doc/library/csv.rst csvwriter.writerow; Modules/_csv.c:1327-1428, :1438-1445", status := .proven
    prop := ``Csv.Mend.Writerow, thm := some ``Csv.Mend.writerow_proven
    notes := "Limits: the write function returns None and calls nothing back; a space as delimiter together with skipinitialspace is left to textlibs-csv-join-field; fewer than 2^31 - 1 fields. Other results, callbacks and fields that are not str are in textlibs-csv-write-result, -field-raises, -str-raises and -writer-iter-fails. Wrong functions refuted (3): raises, emptyLine, noTerminator. Difftest: textlibs_diff.py, csv area (writer)." },
  { id := "textlibs-toml-scalar-value", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["is_unicode_scalar_value"]
    statement := "is_unicode_scalar_value(c) holds exactly for 0 <= c < 0x110000 outside the surrogates U+D800..U+DFFF."
    source := "Lib/tomllib/_parser.py:754-755", status := .proven
    prop := ``Toml.Mend.Scalar, thm := some ``Toml.Mend.scalar_proven
    notes := "TextLibs/TomlMend.lean. Wrong functions refuted there: always true, surrogates accepted, the BMP only, U+D7FF left out. The argument is a non-negative int (int(hex, 16) of the caller)." }
]

end PyLean.TextLibs
