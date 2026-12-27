import PyLean.Registry
import PyLean.PyGrammar.Support.IdentLaw
import PyLean.PyGrammar.Support.CookieLaw
import PyLean.PyGrammar.Support.StateLaw
import PyLean.PyGrammar.Support.PegLaw
import PyLean.PyGrammar.Support.OffsetLaw
import PyLean.PyGrammar.Support.NumLaw
import PyLean.PyGrammar.Support.StrLaw
import PyLean.PyGrammar.Support.ReadLaw
import PyLean.PyGrammar.Support.NextLaw

/-! Registry entries for `PyGrammar/Support`. -/

namespace PyLean.PyGrammar.Support

open PyLean.Registry

def lexerEntries : List Entry := [
  { id := "pygrammar-sup-null", pyFile := "Parser/lexer/lexer.c", pyFns := ["contains_null_bytes"]
    statement := "contains_null_bytes(str, size) is true exactly if one of the size bytes at str is 0."
    source := "Parser/lexer/lexer.c:53-56", status := .proven
    prop := ``NullLaw, thm := some ``nullLaw_proven
    notes := "memchr is a loop. Unique. Refuted: size - 1, size + 1, the first byte only, one byte too late. Difftest difftest/pygrammar_support_diff.py, which calls the C function itself, as for all entries pygrammar-sup-*. Its library includes the 3.15.2 sources unchanged, built with -O1 -DNDEBUG (asserts off), and puts recorders by macro in place of callees: Py_FatalError, _PyTokenizer_Get, _PyTokenizer_ensure_utf8, the tokenizer constructors, PyImport_ImportModuleAttrString, PyLong_FromString, PyOS_string_to_double, the error functions of the parser, _PyAST_Constant and _PyAST_Name; the generated parser is a stub, and the keyword table is taken from Parser/parser.c." },
  { id := "pygrammar-sup-backup", pyFile := "Parser/lexer/lexer.c", pyFns := ["tok_backup"]
    statement := "tok_backup(tok, c), for every state and int c: EOF changes nothing; Py_FatalError 'tokenizer beginning of buffer' if cur is at buf, 'tok_backup: wrong character' if the byte before cur is not c as an unsigned char; else cur and col_offset go back by one and all else stays. After a tok_nextc within the line it restores the state exactly."
    source := "Parser/lexer/lexer.c:100-111", status := .proven
    prop := ``BackupLaw, thm := some ``backupLaw_proven
    notes := "Unique. Refuted: column kept, no check of the character, EOF given back. A NULL buffer is not a case: nothing was read from it." },
  { id := "pygrammar-sup-lookahead", pyFile := "Parser/lexer/lexer.c", pyFns := ["lookahead"]
    statement := "lookahead(tok, test), for every state, test and tok->underflow: characters are read while they agree with test; the result is 1 exactly if all of test came and the next character cannot be part of an identifier (EOF cannot); every character read is given back by tok_backup, last first, with its fatal errors. If the text is in the buffer the answer is that of the text and the state is the same as before."
    source := "Parser/lexer/lexer.c:240-260", status := .proven
    prop := ``LookLaw, thm := some ``lookLaw_proven
    notes := "tok->underflow is an arbitrary function of the state (rc and new state). Unique. Refuted: longer words accepted, text not given back, one character compared. Limits: test is ASCII without NUL, as in every call (C compares with a signed char); an underflow that returns 1 adds a byte. The line in the buffer is shorter than 2**31 - 1 bytes in the second part only." },
  { id := "pygrammar-sup-verify-number", pyFile := "Parser/lexer/lexer.c", pyFns := ["verify_end_of_number"]
    statement := "verify_end_of_number(tok, c, kind), for every state, underflow and warnings filter: 1 with tok_extra_tokens; if c and the text after it are the word and, else, for, or, not, or start with if, in, is, c is given back, SyntaxWarning 'invalid <kind> literal' is given on this line, and c is read again and the result is 1, or 0 if the warning raises; else for an ASCII identifier character c the result is 0 with SyntaxError 'invalid <kind> literal' at the number's end, c not read; else 1 and nothing changes."
    source := "Parser/lexer/lexer.c:263-318", status := .proven
    prop := ``VerifyLaw, thm := some ``verifyLaw_proven
    notes := "First as an equation for every state (end of input, errors while reading), then from the text alone when it is in the buffer. The warning is pygrammar-sup-warn, the error pygrammar-sup-syntaxerror, lookahead pygrammar-sup-lookahead. Unique. Refuted: no keyword allowed, no warning, if/in/is as whole words, c not read again." },
  { id := "pygrammar-sup-verify-identifier", pyFile := "Parser/lexer/lexer.c", pyFns := ["verify_identifier"]
    statement := "verify_identifier(tok), for every state: 1 with tok_extra_tokens, else 0 after a decoding error; malformed UTF-8 in the token gives 0 with the UnicodeDecodeError and E_DECODE; an identifier (PEP 3131) gives 1 and changes nothing; else 0 with cur moved to right after the first character that may not stand there, in bytes, and SyntaxError \"invalid character '<c>' (U+XXXX)\", or 'invalid non-printable character U+XXXX', pointing to it."
    source := "Parser/lexer/lexer.c:322-368; Objects/unicodeobject.c:12159-12191; Objects/stringlib/codecs.h:21-253", status := .proven
    prop := ``IdentLaw, thm := some ``identLaw_proven
    notes := "Also proven: a text that decodes is the UTF-8 of its characters, so that the branch that leaves cur alone for a last character changes nothing. XID_Start, XID_Continue and printable are tables of unicodedata. Unique. Refuted: error at the end of the token, a digit first, malformed text as E_ERROR." },
  { id := "pygrammar-sup-decimal-tail", pyFile := "Parser/lexer/lexer.c", pyFns := ["tok_decimal_tail"]
    statement := "tok_decimal_tail(tok), for every state and underflow: it reads digits and single underscores, each followed by a digit, and returns the first other character, which is read; if an underscore is not followed by a digit the character after it is given back, SyntaxError 'invalid decimal literal' is set there and the result is 0; there is no other way to end."
    source := "Parser/lexer/lexer.c:371-390", status := .proven
    prop := ``TailLaw, thm := some ``tailLaw_proven
    notes := "The C loop has no bound: the model takes a number of rounds, the statement holds for every number that is large enough, and none is only for a loop that is still reading digits. Unique in that sense. Refuted: underscores anywhere, last character given back, error one character late." },
  { id := "pygrammar-sup-continuation", pyFile := "Parser/lexer/lexer.c", pyFns := ["tok_continuation_line"]
    statement := "tok_continuation_line(tok), after a backslash, for every state and underflow: past one optional carriage return, a character that is no newline gives -1 and E_LINECONT; a newline with nothing after it gives -1, E_EOF and cur at the end of the buffer; else the result is the next character, which is given back. When the newline ends the buffer and underflow adds a line, that is its first byte, and the state stands there in column 0."
    source := "Parser/lexer/lexer.c:393-411", status := .proven
    prop := ``ContLaw, thm := some ``contLaw_proven
    notes := "Unique. Refuted: E_LINECONT at the end of the input, no carriage return, the character lost." } ]

def helperEntries : List Entry := [
  { id := "pygrammar-sup-syntaxerror", pyFile := "Parser/tokenizer/helpers.c"
    pyFns := ["_syntaxerror_range", "_PyTokenizer_syntaxerror", "_PyTokenizer_syntaxerror_known_range"]
    statement := "For every state, message and columns: all three return ERRORTOKEN; with E_ERROR already set nothing changes; else the exception is SyntaxError(msg, (filename, lineno, col, text, lineno, end_col)) and done is E_ERROR, all else staying. text is the whole physical line at line_start without its newline, decoded with 'replace'; a positive column in bytes becomes 1 + the number of characters that start before it; -1 is the number of characters read so far, for the end column the start column; 0 stays. _PyTokenizer_syntaxerror uses -1 for both, _known_range the caller's."
    source := "Parser/tokenizer/helpers.c:27-108", status := .proven
    prop := ``SyntaxErrorLaw, thm := some ``syntaxErrorLaw_proven
    notes := "Three laws, one per function, each unique and each with three refuted functions (byte columns, a later error replacing the first, text cut at cur, columns 0, start and end exchanged, end dropped). That the text is decoded again only when its length differs is proven to make no difference. Limits: cur >= line_start; the message is given formatted; an int column wraps at 2**31." },
  { id := "pygrammar-sup-indenterror", pyFile := "Parser/tokenizer/helpers.c", pyFns := ["_PyTokenizer_indenterror"]
    statement := "_PyTokenizer_indenterror(tok) returns ERRORTOKEN, sets done to E_TABSPACE and cur to inp and nothing else, in particular no exception; after it tok_nextc gives EOF without a call of underflow."
    source := "Parser/tokenizer/helpers.c:111-116", status := .proven
    prop := ``IndentLaw, thm := some ``indentLaw_proven
    notes := "Unique. Refuted: an exception at once, cur kept, E_ERROR." },
  { id := "pygrammar-sup-warn", pyFile := "Parser/tokenizer/helpers.c"
    pyFns := ["_PyTokenizer_parser_warn", "_PyTokenizer_warn_invalid_escape_sequence"]
    statement := "For every state and every warnings filter, which may raise anything: with report_warnings off both return 0 and do nothing; else each makes one call PyErr_WarnExplicitObject(category, message, filename, lineno, module). If it does not raise the result is 0. In _PyTokenizer_parser_warn an exception of the category or a subclass becomes SyntaxError(message) where reading stands, any other stays, and the result is -1 with E_ERROR. In _PyTokenizer_warn_invalid_escape_sequence a SyntaxWarning becomes a SyntaxError with the shorter message 'Did you mean ...' and the result is ERRORTOKEN, any other gives -1 and done stays; a character that is negative as char is OverflowError from PyUnicode_FromFormat."
    source := "Parser/tokenizer/helpers.c:133-172, :222-254", status := .proven
    prop := ``WarnLaw, thm := some ``warnLaw_proven
    notes := "Two laws, each unique with three refuted functions. The filter is a function of the earlier warnings and this one. Limit: code run by the filter does not reach the tokenizer." },
  { id := "pygrammar-sup-normal-name", pyFile := "Parser/tokenizer/helpers.c", pyFns := ["get_normal_name"]
    statement := "get_normal_name(s), for every string: with the whole name in lower case and - for _, it is utf-8 if that is utf-8 or starts with utf-8-; iso-8859-1 if it is latin-1, iso-8859-1 or iso-latin-1 or starts with one of them and -; else s unchanged. That C looks at 12 characters makes no difference."
    source := "Parser/tokenizer/helpers.c:377-403", status := .proven
    prop := ``NormalLaw, thm := some ``normalLaw_proven
    notes := "Unique. Refuted: case kept, latin-1 kept, utf-8x taken for utf-8." },
  { id := "pygrammar-sup-coding-spec", pyFile := "Parser/tokenizer/helpers.c", pyFns := ["get_coding_spec"]
    statement := "get_coding_spec on the size bytes at s: if the first character that is not a space, tab or form feed is a # more than six bytes before the end, *spec is the normal name of the first cookie from there: coding, then : or =, spaces and tabs, and the longest nonempty run of letters, digits, -, _ and ., where the word coding starts more than six bytes before the end too; else, or without such a cookie, *spec is NULL. The result is 1."
    source := "Parser/tokenizer/helpers.c:407-453; PEP 263", status := .proven
    prop := ``SpecLaw, thm := some ``specLaw_proven
    notes := "Unique. Refuted: cookie outside a comment, name as written, search ended by an empty name. Limit: allocation succeeds (else 0 with MemoryError)." },
  { id := "pygrammar-sup-check-coding", pyFile := "Parser/tokenizer/helpers.c", pyFns := ["_PyTokenizer_check_coding_spec"]
    statement := "_PyTokenizer_check_coding_spec(line, size, tok, set_readline), for every state and set_readline, which may fail with any exception: a continuation line ends the search (STATE_NORMAL); without a cookie the search goes on after a blank or comment line and ends after any other; a cookie ends it: with no encoding known set_readline is called unless the name is utf-8, a failure goes through _PyTokenizer_raise_init_error and _PyTokenizer_error_ret with result 0, else the name is stored; with an encoding known (BOM) an equal name is fine, another is SyntaxError 'encoding problem: <name> with BOM' on this line from column 0 to its end, with E_DECODE, the buffers gone and result 0."
    source := "Parser/tokenizer/helpers.c:460-510", status := .proven
    prop := ``CheckLaw, thm := some ``checkLaw_proven
    notes := "Unique for size < 2**31, which the source asserts. Refuted: cookie over BOM, code lines not ending the search, set_readline called for utf-8. _PyTokenizer_raise_init_error is a function of this model and has no entry. Limits: tok->filename is not NULL when set_readline fails, as for every caller with a file; str() of the exception does not raise; tok->end, which becomes NULL with the buffers, is not in the model." } ]

def stateEntries : List Entry := [
  { id := "pygrammar-sup-tok-new", pyFile := "Parser/lexer/state.c", pyFns := ["_PyTokenizer_tok_new"]
    statement := "_PyTokenizer_tok_new() is NULL with MemoryError if calloc fails, else a state in which every field of struct tok_state has the value the lexer starts from: pointers NULL, E_OK, tab size 8, both indentation stacks at column 0, beginning of a line, columns -1, warnings on, regular mode, no open bracket or string, and 0 in every other field, array element and mode; the exception that is set stays."
    source := "Parser/lexer/state.c:12-67", status := .proven
    prop := ``NewLaw, thm := some ``newLaw_proven
    notes := "The assignments run in order on the memory that calloc gives; the fields that are not assigned (line_start, multi_line_start, first_lineno, barry_as_bdfl, the rest of the arrays) are 0 through calloc only. Unique. Refuted: malloc, no MemoryError, atbol 0, col_offset 0." },
  { id := "pygrammar-sup-token", pyFile := "Parser/lexer/state.c"
    pyFns := ["_PyToken_Init", "_PyLexer_token_setup", "_PyLexer_type_comment_token_setup"]
    statement := "_PyToken_Init sets metadata to NULL and leaves the other bytes. _PyLexer_token_setup returns the type and sets every field but metadata: the bracket depth, the end on the current line, the start there too or on the first line of the string for STRING, FSTRING_MIDDLE and TSTRING_MIDDLE, both pointers, and the columns starting_col_offset and col_offset, or -1 without text. _PyLexer_type_comment_token_setup does so with the caller's columns and the current line. After _PyToken_Init the filled token does not depend on what the memory held."
    source := "Parser/lexer/state.c:98-137", status := .proven
    prop := ``TokenLaw, thm := some ``tokenLaw_proven
    notes := "Three laws, one per function, each unique with three refuted functions. The assert that both pointers are NULL or neither is not assumed." } ]

def parserEntries : List Entry := [
  { id := "pygrammar-sup-interactive-exit", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_interactive_exit"]
    statement := "_PyPegen_interactive_exit(p) returns NULL, and if the caller of the parser gave a place for an error code it holds E_EOF (11) after it, whatever it held; without one nothing happens."
    source := "Parser/pegen.c:18-24", status := .proven
    prop := ``ExitLaw, thm := some ``exitLaw_proven
    notes := "Unique. Refuted: code kept, code without a place, E_DONE, a result." },
  { id := "pygrammar-sup-offset-line", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_byte_offset_to_character_offset_line"]
    statement := "_PyPegen_byte_offset_to_character_offset_line(line, col, end), for a str without surrogates and end at most its length in UTF-8: from the first byte of a character it is the number of characters that start from there and before end; from inside a character, with col < end, it is -1 with ValueError 'Invalid UTF-8 sequence'; for end <= col it is 0."
    source := "Parser/pegen.c:27-49", status := .proven
    prop := ``OffsetLineLaw, thm := some ``offsetLineLaw_proven
    notes := "Positions are bytes of the UTF-8 text and results are characters. Unique there. Refuted: the difference in bytes, the character that holds end left out, a start inside a character not seen. Limit: past the end the C code reads what follows the string." },
  { id := "pygrammar-sup-offset-raw", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_byte_offset_to_character_offset_raw"]
    statement := "_PyPegen_byte_offset_to_character_offset_raw(str, col): on the UTF-8 of any text without NUL it is the number of characters that start before byte col, where the final NUL is one more character and nothing follows it; on any bytes it is the length of the first col bytes, NUL included, decoded with 'replace'."
    source := "Parser/pegen.c:52-66", status := .proven
    prop := ``OffsetRawLaw, thm := some ``offsetRawLaw_proven
    notes := "The first part rests on a proof that the decoder makes one character of each and one U+FFFD of a character cut short. Unique. Refuted: the column itself, the end without the NUL, one byte less, an error past the end. col is not negative (assert)." },
  { id := "pygrammar-sup-offset-str", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_byte_offset_to_character_offset"]
    statement := "_PyPegen_byte_offset_to_character_offset(line, col): with a surrogate in line it is -1 with the UnicodeEncodeError of PyUnicode_AsUTF8; else the number of characters that start before byte col, where the text ends at its first NUL, which counts."
    source := "Parser/pegen.c:69-76", status := .proven
    prop := ``OffsetStrLaw, thm := some ``offsetStrLaw_proven
    notes := "Unique. Refuted: surrogates let through, columns in characters, the exception with another result." },
  { id := "pygrammar-sup-keyword", pyFile := "Parser/pegen.c", pyFns := ["_get_keyword_or_name_type"]
    statement := "_get_keyword_or_name_type(p, token), for every table whose list n holds words of n bytes: the type of the reserved word that the name is, else NAME, also for a name longer than every list. The table of Parser/parser.c is such a table, with 35 words, those of keyword.kwlist."
    source := "Parser/pegen.c:163-179; Parser/parser.c:20-80", status := .proven
    prop := ``KeyLaw, thm := some ``keyLaw_proven
    notes := "The name has no NUL and end_col_offset - col_offset is its length, as the tokenizer makes it. Unique there. Refuted: a common beginning is enough, last list not searched, first word of a list only." },
  { id := "pygrammar-sup-init-token", pyFile := "Parser/pegen.c", pyFns := ["initialize_token"]
    statement := "initialize_token(p, token, new, type), for every state: the token gets the type (a name that of its reserved word), the bytes, the metadata, the level and the lines; both columns count from starting_col_offset if the tokenizer is on starting_lineno; its memos stay; fill goes up by one. Then for ERRORTOKEN the result is that of _Pypegen_raise_decode_error if the tokenizer is at E_DECODE, else of _Pypegen_tokenizer_error, else 0."
    source := "Parser/pegen.c:182-220", status := .proven
    prop := ``InitTokenLaw, thm := some ``initTokenLaw_proven
    notes := "The two error functions are arbitrary. Unique. Refuted: shift on every line, no reserved words, E_DECODE for all errors, metadata lost." },
  { id := "pygrammar-sup-expect-forced", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_expect_forced_result"]
    statement := "_PyPegen_expect_forced_result(p, result, expected): NULL and nothing else if error_indicator is 1, even with a result; else the result; else NULL after one call that raises SyntaxError 'expected (<expected>)'."
    source := "Parser/pegen.c:422-432", status := .proven
    prop := ``ForcedLaw, thm := some ``forcedLaw_proven
    notes := "_PyPegen_raise_error is arbitrary. Unique. Refuted: error_indicator not looked at, the result passed on after an error, another message." },
  { id := "pygrammar-sup-identifier", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_new_identifier"]
    statement := "_PyPegen_new_identifier(p, n), for every byte string, import and normalize: malformed UTF-8 is its UnicodeDecodeError; ASCII is taken as it is; other text goes through unicodedata.normalize('NFKC', text), imported once, whose exceptions come out and whose result, if not a str, is TypeError; None, True and False, after that, are ValueError; else the text is the result. After every exception the result is NULL and error_indicator is 1."
    source := "Parser/pegen.c:495-562", status := .proven
    prop := ``IdLaw, thm := some ``idLaw_proven
    notes := "Unique. Refuted: ASCII normalized, nothing normalized, constants not looked for after normalization, other types let through. Limits: the type name in the message is cut after 200 characters of ASCII; interning is not shown." },
  { id := "pygrammar-sup-string-token", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_string_token"]
    statement := "_PyPegen_string_token(p), for every state and _PyPegen_fill_token: if all tokens are used the next is read, and a failure gives NULL and error_indicator 1; then a token of type STRING is the result and mark goes up; another gives NULL and stays."
    source := "Parser/pegen.c:592-595, :404-419", status := .proven
    prop := ``StringTokenLaw, thm := some ``stringTokenLaw_proven
    notes := "This is the whole of _PyPegen_expect_token at STRING. Unique. Refuted: NAME, mark kept, error_indicator not set." },
  { id := "pygrammar-sup-parse-number", pyFile := "Parser/pegen.c", pyFns := ["parsenumber_raw", "parsenumber"]
    statement := "For every NUMBER token: parsenumber drops the underscores and is parsenumber_raw of the rest. parsenumber_raw gives a decimal, 0x, 0o or 0b integer below 2**63 its value at once; the text of a larger one goes to PyLong_FromString, whose exception comes out; with a point, an exponent or j it is what PyOS_string_to_double makes of the text, as float, or as complex with real part 0 if it ends with j or J."
    source := "Parser/pegen.c:615-656, :659-685; Python/mystrtoul.c:100-297", status := .proven
    prop := ``NumLaw, thm := some ``numLaw_proven
    notes := "Two laws, one per function, each unique on number tokens with three or four refuted functions. PyOS_strtoul and PyOS_strtol are modelled with ERANGE and the conversion to long; that the first branch for 2**63 to 2**64-1 and the one for ERANGE agree is part of the proof. PyLong_FromString and PyOS_string_to_double are arbitrary." },
  { id := "pygrammar-sup-number-token", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_number_token"]
    statement := "_PyPegen_number_token(p), for every state and callee: NULL if the next token is no NUMBER; with an underscore and feature_version < 6 the SyntaxError 'Underscores in numeric literals are only supported in Python 3.6 and greater' and error_indicator 1; else the Constant with the value of parsenumber, no kind and the place of the token; if that raises, error_indicator is 1 and the exception stays, but an exact ValueError becomes SyntaxError '<text> - Consider hexadecimal for huge integer literals to avoid decimal conversion limits.' on the lines of the token without columns."
    source := "Parser/pegen.c:688-741", status := .proven
    prop := ``NumTokLaw, thm := some ``numTokLaw_proven
    notes := "_PyPegen_expect_token at NUMBER is stated in the same law; parsenumber is pygrammar-sup-parse-number. Unique. Refuted: underscore error without error_indicator, every exception turned into the hint, columns in the hint, wrong end." },
  { id := "pygrammar-sup-bad-single", pyFile := "Parser/pegen.c", pyFns := ["bad_single_statement"]
    statement := "bad_single_statement(p) is true exactly if the buffer, from cur to the NUL, holds a byte that is no space, tab, newline or form feed and has no # before it on its line."
    source := "Parser/pegen.c:747-770", status := .proven
    prop := ``SingleLaw, thm := some ``singleLaw_proven
    notes := "Unique. Refuted: comments count, only the first comment is skipped, carriage returns are blank." },
  { id := "pygrammar-sup-parser-flags", pyFile := "Parser/pegen.c", pyFns := ["compute_parser_flags"]
    statement := "compute_parser_flags(flags): NULL gives 0; else bit 1 of the result is bit 9 of cf_flags (DONT_IMPLY_DEDENT), bit 4 is bit 11 (IGNORE_COOKIE), bit 5 is bit 22 (BARRY_AS_BDFL), bit 6 is bit 12 (TYPE_COMMENTS), bit 8 is bit 14 (ALLOW_INCOMPLETE_INPUT), and all others are 0."
    source := "Parser/pegen.c:773-795", status := .proven
    prop := ``FlagsLaw, thm := some ``flagsLaw_proven
    notes := "For every cf_flags. Unique. Refuted: flags passed through, ALLOW_INCOMPLETE_INPUT dropped, DONT_IMPLY_DEDENT always." },
  { id := "pygrammar-sup-parser-new", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_Parser_New"]
    statement := "_PyPegen_Parser_New(tok, start_rule, flags, feature_version, errcode, source, arena), whatever malloc finds in the memory: a parser with one zero token, mark, fill and all counters 0, size 1, n_keyword_lists -1, room for ten type comments, the arguments, and tok with type_comments from bit 6 of flags. If one of the four allocations fails: NULL and MemoryError, with type_comments set unless it was the first."
    source := "Parser/pegen.c:800-857", status := .proven
    prop := ``NewPLaw, thm := some ``newPLaw_proven
    notes := "Unique. Refuted: a field left as malloc found it, type comments always, NULL without an exception, no token allocated. The keyword tables and the arena are compared by the difftest only." },
  { id := "pygrammar-sup-reset-parser", pyFile := "Parser/pegen.c", pyFns := ["reset_parser_state_for_error_pass"]
    statement := "reset_parser_state_for_error_pass(p), for every state: last_stmt_location is 0, the first fill tokens lose their memos and nothing else, mark is 0, call_invalid_rules 1, and the tokenizer at a prompt stops asking for lines; all else is as it was."
    source := "Parser/pegen.c:872-886", status := .proven
    prop := ``ResetLaw, thm := some ``resetLaw_proven
    notes := "Unique. Refuted: memos kept, invalid rules off, tokens forgotten, prompt still asked." },
  { id := "pygrammar-sup-end-of-source", pyFile := "Parser/pegen.c", pyFns := ["_is_end_of_source"]
    statement := "_is_end_of_source(p) is true exactly if the tokenizer stopped with E_EOF, E_EOFS or E_EOLS."
    source := "Parser/pegen.c:889-892", status := .proven
    prop := ``EndLaw, thm := some ``endLaw_proven
    notes := "Unique. Refuted: E_EOF only, every error, E_DONE too." },
  { id := "pygrammar-sup-run-from-string", pyFile := "Parser/pegen.c", pyFns := ["_PyPegen_run_parser_from_string"]
    statement := "_PyPegen_run_parser_from_string(str, start_rule, filename, flags, arena, module), for every tokenizer constructor and parser run: the tokenizer is _PyTokenizer_FromUTF8 with PyCF_IGNORE_COOKIE, else _PyTokenizer_FromString, with exec_input for Py_file_input only; if it gives NULL the result is NULL with its exception after _PyTokenizer_raise_init_error(filename), or MemoryError; else the parser of _PyPegen_Parser_New runs once and its result and exception are the result. It sees the file name, the module, barry_as_bdfl from CO_FUTURE_BARRY_AS_BDFL, the parser flags, no errcode, and cf_feature_version with PyCF_ONLY_AST, else 15."
    source := "Parser/pegen.c:1052-1096", status := .proven
    prop := ``RunLaw, thm := some ``runLaw_proven
    notes := "Unique. Refuted: cf_feature_version without PyCF_ONLY_AST, the cookie looked at always, the exception without the file name, the module dropped. Limits: str and the argument preserve_crlf 0 of the constructor are not in the model; str() of the exception does not raise." },
  { id := "pygrammar-sup-error-line", pyFile := "Parser/pegen_errors.c", pyFns := ["get_error_line_from_tokenizer_buffers"]
    statement := "get_error_line_from_tokenizer_buffers(p, lineno), for every text: empty if a prompt has no source yet; else line lineno (from starting_lineno if that is not 0) of the source of the statement at a prompt or of the string, at most the line after the last newline that has been read, at least the first, without its newline, decoded with 'replace'."
    source := "Parser/pegen_errors.c:244-284", status := .proven
    prop := ``ErrLineLaw, thm := some ``errLineLaw_proven
    notes := "The end of what has been read is interactive_src_end or inp; if it is before the text, the end of the text. Unique. Refuted: empty line past the end, lines from 0, starting_lineno not used." },
  { id := "pygrammar-sup-stack-overflow", pyFile := "Parser/pegen_errors.c", pyFns := ["_Pypegen_stack_overflow"]
    statement := "_Pypegen_stack_overflow(p), for every state: error_indicator is 1 and the exception is MemoryError 'Parser stack overflowed - Python source too complex to parse', in place of any other; nothing else changes."
    source := "Parser/pegen_errors.c:427-432", status := .proven
    prop := ``OverflowLaw, thm := some ``overflowLaw_proven
    notes := "Unique. Refuted: an earlier exception kept, error_indicator not set, level reset." },
  { id := "pygrammar-sup-warn-escape", pyFile := "Parser/string_parser.c", pyFns := ["warn_invalid_escape_sequence"]
    statement := "warn_invalid_escape_sequence(p, buffer, first_invalid_escape, t), for every state and warnings filter: 0 and nothing else in the second pass, and for a brace in FSTRING_MIDDLE, FSTRING_END, TSTRING_MIDDLE or TSTRING_END; else one warning, SyntaxWarning from feature version 12 on, else DeprecationWarning, with the octal text (three characters) for a digit from 4 to 7, on the line of the token plus the newlines before the escape. If it raises that category or a subclass: -1, known_err_token is t, and SyntaxError with the shorter text from column col - 1 to col + 1 of that line, in bytes, where col counts from the last newline, or from the token plus its opening quotes; another exception stays, with -1; else 0."
    source := "Parser/string_parser.c:14-119", status := .proven
    prop := ``WarnEscLaw, thm := some ``warnEscLaw_proven
    notes := "RAISE_ERROR_KNOWN_LOCATION is arbitrary and gets these arguments. Unique. The string prefix is not counted, and for a str the buffer is the text that decode_unicode_with_escapes has rewritten, with ten bytes for each character that is not ASCII, so the column is then not that in the source (notes of bugs/pygrammar-fstring-escape-warning-line.yaml). Refuted: warning in the second pass, column of a later line from the token, SyntaxWarning for old versions, every exception turned. Limits: code run by the filter does not reach the parser; the text after an octal escape is ASCII, as both callers make it (%.3s would drop a character cut short)." },
  { id := "pygrammar-sup-decode-utf8", pyFile := "Parser/string_parser.c", pyFns := ["decode_utf8"]
    statement := "decode_utf8(&s, end): the longest run of bytes from 0x80 on at s is decoded, strictly, with its UnicodeDecodeError, and s is moved past all of it, also after an error."
    source := "Parser/string_parser.c:122-132", status := .proven
    prop := ``DecLaw, thm := some ``decLaw_proven
    notes := "Unique. Refuted: one character of two bytes, the whole text, the pointer kept after an error." },
  { id := "pygrammar-sup-bytes-escapes", pyFile := "Parser/string_parser.c", pyFns := ["decode_bytes_with_escapes"]
    statement := "decode_bytes_with_escapes(p, s, len, t), for every decoder, filter and state: an exception of _PyBytes_DecodeEscape2 comes out with NULL; without an invalid escape the bytes are the result; else warn_invalid_escape_sequence is called once with the string and the place of the first one, and the bytes are the result unless it gives less than 0, when it is NULL with that exception."
    source := "Parser/string_parser.c:221-239", status := .proven
    prop := ``BytesLaw, thm := some ``bytesLaw_proven
    notes := "warn_invalid_escape_sequence is the mirror of pygrammar-sup-warn-escape. Unique. Refuted: result in spite of the error, no warning, place of the escape lost." } ]

def iterEntries : List Entry := [
  { id := "pygrammar-sup-read-string", pyFile := "Parser/tokenizer/readline_tokenizer.c", pyFns := ["tok_readline_string"]
    statement := "tok_readline_string(tok), for every state, codec and readline, which may raise and leave any state: StopIteration or a subclass is cleared, 1, nothing added; any other exception of readline or the codec, a TypeError 'readline() returned a non-bytes object' (with an encoding, for anything but bytes) or 'readline() returned a non-string object' (without one, for anything but str), or the UnicodeEncodeError for a surrogate stays, with 0, E_DECODE and no buffer; no room in the buffer is 0 with E_NOMEM; else the text is added at inp in UTF-8, line_start is cur, and the result is 1."
    source := "Parser/tokenizer/readline_tokenizer.c:10-68", status := .proven
    prop := ``ReadLaw, thm := some ``readLaw_proven
    notes := "The state after the call of readline is used, not the one before. Unique. Refuted: every exception ends the text, str accepted with an encoding, line_start at the new text, the state before the call. Limits: _PyLexer_tok_reserve_buf only says whether there is room; what lies in the buffer after the text is not kept; code run by the codec does not reach the tokenizer." },
  { id := "pygrammar-sup-underflow-readline", pyFile := "Parser/tokenizer/readline_tokenizer.c", pyFns := ["tok_underflow_readline"]
    statement := "tok_underflow_readline(tok), for every state, readline and _PyTokenizer_ensure_utf8: between tokens and outside f-strings cur and inp go back to buf; then tok_readline_string runs, and its failure is the result; with nothing to read, 0 and E_EOF; else a line that does not end with a newline gets one and implicit_newline is 1, for others 0; lineno goes up, col_offset is 0; without an encoding the text is looked at by _PyTokenizer_ensure_utf8, whose refusal gives 0, E_DECODE and no buffer; the result is whether done is E_OK."
    source := "Parser/tokenizer/readline_tokenizer.c:71-102", status := .proven
    prop := ``UnderLaw, thm := some ``underLaw_proven
    notes := "tok_readline_string is the mirror of pygrammar-sup-read-string. Unique. Refuted: implicit_newline never set, text not looked at, no E_EOF, buffer never reused." },
  { id := "pygrammar-sup-from-readline", pyFile := "Parser/tokenizer/readline_tokenizer.c", pyFns := ["_PyTokenizer_FromReadline"]
    statement := "_PyTokenizer_FromReadline(readline, enc, exec_input, preserve_crlf): a fresh state (all fields) with an empty buffer of 8192 bytes, a copy of enc or NULL, STATE_NORMAL, the callable and tok_underflow_readline; exec_input and preserve_crlf do nothing and no line is read. If one of the two or three allocations fails: NULL and MemoryError."
    source := "Parser/tokenizer/readline_tokenizer.c:105-131", status := .proven
    prop := ``FromReadLaw, thm := some ``fromReadLaw_proven
    notes := "A fresh state is that of pygrammar-sup-tok-new. Unique. Refuted: encoding dropped, no exception without memory, STATE_SEEK_CODING. BUFSIZ is 8192, as in glibc." },
  { id := "pygrammar-sup-from-utf8", pyFile := "Parser/tokenizer/utf8_tokenizer.c", pyFns := ["_PyTokenizer_FromUTF8"]
    statement := "_PyTokenizer_FromUTF8(str, exec_input, preserve_crlf): a fresh state (all fields) whose buf, cur, inp, end, input and str are the text that _PyTokenizer_translate_newlines makes with the same arguments, with encoding 'utf-8', enc NULL, STATE_NORMAL and tok_underflow_string; nothing is read, no cookie is looked for and the bytes are not checked. If an allocation fails: NULL and MemoryError."
    source := "Parser/tokenizer/utf8_tokenizer.c:31-55", status := .proven
    prop := ``FromUtf8Law, thm := some ``fromUtf8Law_proven
    notes := "_PyTokenizer_translate_newlines is an arbitrary function; the difftest uses the real one. Exception to the last sentence: if the realloc that shrinks its result fails, it gives NULL without an exception. Unique. Refuted: preserve_crlf dropped, the text counted as read, the text not translated." },
  { id := "pygrammar-sup-iter-new", pyFile := "Python/Python-tokenize.c", pyFns := ["tokenizeriter_new_impl"]
    statement := "TokenizerIter(readline, *, extra_tokens, encoding): _PyTokenizer_FromReadline(readline, encoding, 1, 1), whose exception comes out; its state gets the file name '<string>' and tok_extra_tokens if extra_tokens is true; the iterator is not done, keeps no line, and its three numbers are 0. MemoryError if one of the two objects cannot be made."
    source := "Python/Python-tokenize.c:57-86", status := .proven
    prop := ``IterNewLaw, thm := some ``iterNewLaw_proven
    notes := "The constructor is an arbitrary function of its three arguments. Unique. Refuted: extra tokens always, encoding dropped, preserve_crlf 0, no file name." },
  { id := "pygrammar-sup-iter-error", pyFile := "Python/Python-tokenize.c", pyFns := ["_tokenizer_error"]
    statement := "_tokenizer_error(it), for every state: an exception that is set stays, -1. E_EOF: -1, SyntaxError 'unexpected EOF in multi-line statement' at this line, offset the bytes in the buffer as a C int, text from the file of this name if there is one. E_INTR: -1, KeyboardInterrupt. E_NOMEM: -1, MemoryError. Anything else with an empty buffer, as after an exception of readline or of the codec: -1, MemoryError. Else 0 with an exception set: E_TOKEN SyntaxError 'invalid token'; E_TABSPACE TabError 'inconsistent use of tabs and spaces in indentation'; E_TOODEEP IndentationError 'too many levels of indentation'; E_DEDENT IndentationError 'unindent does not match any outer indentation level'; E_LINECONT SyntaxError 'unexpected character after line continuation character'; others SyntaxError 'unknown tokenization error'; with the line number, the buffer without its last newline, the offset in characters after that newline, and no end."
    source := "Python/Python-tokenize.c:89-182", status := .proven
    prop := ``ErrLaw, thm := some ``errLaw_proven
    notes := "For all states and without hypothesis: the assert at :143, that a buffer ends with a newline, is not used, and a build that checks it stops where it fails. An empty buffer gives the size -1, which PyUnicode_DecodeUTF8 refuses (Objects/unicodeobject.c:5331-5334); a second next() on tokenize._generate_tokens_from_c_tokenizer after an exception of readline gets there. The offset is that of pygrammar-sup-offset-str; PyErr_ProgramTextObject is arbitrary. Unique. Refuted: IndentationError for E_TABSPACE, earlier exception lost, offset in bytes, newline in the text, an empty buffer as an empty line." },
  { id := "pygrammar-sup-iter-line", pyFile := "Python/Python-tokenize.c", pyFns := ["_get_current_line"]
    statement := "_get_current_line(it, line_start, size, &line_changed): if tok->lineno is not last_lineno, the size bytes at line_start decoded with 'replace', which are kept, with byte_col_offset_diff 0 and line_changed as it was; else the line that was kept, line_changed 0, and nothing else changes."
    source := "Python/Python-tokenize.c:185-203", status := .proven
    prop := ``CurrentLaw, thm := some ``currentLaw_proven
    notes := "Limit: size is not negative, as the caller makes it. Unique. Refuted: never kept, the difference carried over, line_changed not cleared." },
  { id := "pygrammar-sup-iter-columns", pyFile := "Python/Python-tokenize.c", pyFns := ["_get_col_offsets"]
    statement := "_get_col_offsets(it, token, line_start, line, line_changed, lineno, end_lineno, &col, &end_col), for every state: both columns, byte_col_offset_diff, the two line numbers that are kept and the exception, exactly, for a token on one line or many, a line that is new or kept, a token without text, and one that starts before line_start, which leaves the column, and the end and the difference too if it ends before tok->line_start. And what it is for: a token of one line from the first byte of character i to that of character j is at the columns i and j if the line is new or the difference is bytes less characters before i, and the difference is then bytes less characters before j."
    source := "Python/Python-tokenize.c:206-240", status := .proven
    prop := ``ColLaw, thm := some ``colLaw_proven
    notes := "Counting is pygrammar-sup-offset-line and -raw. Hypotheses: start and end are both NULL or neither (Parser/lexer/state.c:119), and not a token with one line number that starts before line_start and ends at tok->line_start or after, for which the C code reads before the line (:228); no caller is known to make one. Unique there. Refuted: a column without the check of :212, columns in bytes, difference dropped, a token of many lines taken as one, a kept line taken as new. As in the C code, an exception from counting is left set and -1 used." },
  { id := "pygrammar-sup-iter-next", pyFile := "Python/Python-tokenize.c", pyFns := ["tokenizeriter_next"]
    statement := "tokenizeriter_next(it), for every state and result of _PyTokenizer_Get: ERRORTOKEN gives no item and the exception that is set, else that of _tokenizer_error; a done iterator StopIteration 'EOF' whatever comes; text that is not UTF-8 the UnicodeDecodeError; else (type, text, (line, col), (end line, end col), line), where a string starts at first_lineno and its line at multi_line_start, an added newline is not part of the line, and the columns are those of _get_col_offsets. With extra_tokens: types between DEDENT and OP become OP; ENDMARKER, and DEDENT at E_EOF, are at column 0 of the next line with an empty line; NEWLINE ends one column later and its text is '\\n', or '\\r\\n' after a carriage return, unless the newline was added; NL for an added newline has no text. After ENDMARKER the iterator is done. If the line did not change and none was ever kept (tok->lineno still 0, as for empty input without extra_tokens) there is no item and no exception."
    source := "Python/Python-tokenize.c:243-350", status := .proven
    prop := ``NextLaw, thm := some ``nextLaw_proven
    notes := "_tokenizer_error, _get_current_line and _get_col_offsets are the mirrors of the entries pygrammar-sup-iter-error, -line and -columns, with their limits: a token on one line that starts before line_start and ends at tok->line_start or after is left out. Unique. Refuted: ENDMARKER does not end it, operators keep their types, an added newline shown, a done iterator goes on, a string starts on its last line. For NEWLINE with an added newline the C code uses the text after giving up its reference (:319-329); the lexer makes it empty or a carriage return there, objects that never die." } ]

def entries : List Entry := lexerEntries ++ helperEntries ++ stateEntries ++ parserEntries ++ iterEntries

end PyLean.PyGrammar.Support
