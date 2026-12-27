import PyLean.Registry
import PyLean.PyGrammar.Support.IdentLaw
import PyLean.PyGrammar.Support.CookieLaw
import PyLean.PyGrammar.Support.StateLaw

/-! Registry entries for `PyGrammar/Support`. -/

namespace PyLean.PyGrammar.Support

open PyLean.Registry

def lexerEntries : List Entry := [
  { id := "pygrammar-sup-null", pyFile := "Parser/lexer/lexer.c", pyFns := ["contains_null_bytes"]
    statement := "contains_null_bytes(str, size) is true exactly if one of the size bytes at str is 0."
    source := "Parser/lexer/lexer.c:53-56", status := .proven
    prop := ``NullLaw, thm := some ``nullLaw_proven
    notes := "memchr is a loop. Unique. Refuted: size - 1, size + 1, the first byte only, one byte too late. Difftest difftest/pygrammar_support_diff.py, which calls the C function itself, as for all entries pygrammar-sup-*." },
  { id := "pygrammar-sup-backup", pyFile := "Parser/lexer/lexer.c", pyFns := ["tok_backup"]
    statement := "tok_backup(tok, c), for every state and int c: EOF changes nothing; Py_FatalError 'tokenizer beginning of buffer' if cur is at buf, 'tok_backup: wrong character' if the byte before cur is not c as an unsigned char; else cur and col_offset go back by one and all else stays. After a tok_nextc within the line it restores the state exactly."
    source := "Parser/lexer/lexer.c:100-111", status := .proven
    prop := ``BackupLaw, thm := some ``backupLaw_proven
    notes := "Unique. Refuted: column kept, no check of the character, EOF given back. A NULL buffer is not a case: nothing was read from it." },
  { id := "pygrammar-sup-lookahead", pyFile := "Parser/lexer/lexer.c", pyFns := ["lookahead"]
    statement := "lookahead(tok, test), for every state, test and tok->underflow: characters are read while they agree with test; the result is 1 exactly if all of test came and the next character cannot be part of an identifier (EOF cannot); every character read is given back by tok_backup, last first, with its fatal errors. If the text is in the buffer the answer is that of the text and the state is the same as before."
    source := "Parser/lexer/lexer.c:240-260", status := .proven
    prop := ``LookLaw, thm := some ``lookLaw_proven
    notes := "tok->underflow is an arbitrary function of the state (rc and new state). Unique. Refuted: longer words accepted, text not given back, one character compared. Limit: an underflow that returns 1 adds a byte. The line in the buffer is shorter than 2**31 - 1 bytes in the second part only." },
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
    notes := "Unique for size < 2**31, which the source asserts. Refuted: cookie over BOM, code lines not ending the search, set_readline called for utf-8. _PyTokenizer_raise_init_error is a function of this model and has no entry." } ]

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

def entries : List Entry := lexerEntries ++ helperEntries ++ stateEntries

end PyLean.PyGrammar.Support
