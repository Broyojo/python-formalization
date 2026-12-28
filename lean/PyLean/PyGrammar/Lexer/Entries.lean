import PyLean.Registry
import PyLean.PyGrammar.RowNames
import PyLean.PyGrammar.Lexer.Props
import PyLean.PyGrammar.Lexer.Stacks
import PyLean.PyGrammar.Lexer.TokPyProps
import PyLean.PyGrammar.Lexer.TokPyMend
import PyLean.PyGrammar.Lexer.TokPyGen
import PyLean.PyGrammar.Lexer.TokPyRepr
import PyLean.PyGrammar.Lexer.TokPyOpen
import PyLean.PyGrammar.Lexer.TokPyFormat
import PyLean.PyGrammar.Lexer.TokMain
import PyLean.PyGrammar.Lexer.TokCompile

/-! Registry entries for the `Lexer` part of `PyGrammar`. -/

namespace PyLean.PyGrammar.Lexer

open PyLean.Registry

def entries : List Entry := [
  { id := "pygrammar-lex-stacks"
    pyFile := "Parser/lexer/lexer.c"
    pyFns := Rows.lex_stacks
    statement := "Across any call of tok_get on a sound state, level matches parenstack, indent " ++
      "matches indstack and altindstack, tok_mode_stack_index matches the mode stack, each stays " ++
      "within its fixed C array, indentation columns strictly increase, and the mode index is " ++
      "never decremented at the regular mode."
    source := "invariant: writes to the fixed-size arrays of struct tok_state stay in bounds"
    status := .proven
    prop := ``LexStacks
    thm := some ``lexStacks_proven
    notes := "Says nothing about which tokens come out. Depends on the bracket, indentation and " ++
      "f-string mode code; the number, string and identifier branches only have to leave the " ++
      "stacks alone." },
  { id := "pygrammar-lex-accepts-valid"
    pyFile := "Parser/lexer/lexer.c"
    pyFns := []
    statement := "Every source the compiler accepts tokenizes through TokenizerIter with no " ++
      "exception: the string and readline front ends of the lexer agree on validity."
    source := "invariant"
    status := .open
    prop := ``TokenizeAcceptsValid
    notes := "Refuted on 3.14.7 by a stale expression size, pygrammar-lex-tokenize-memoryerror. " ++
      "3.15.2 reads the expression from tok->buf and that input tokenizes " ++
      "(staleExprSize_tokenizes). The statement quantifies over all source, and a proof would " ++
      "relate the parser and both front ends; nothing here does that yet." },
  { id := "pygrammar-lex-debug-text"
    pyFile := "Parser/lexer/lexer.c"
    pyFns := []
    statement := "The debug text of f'{expr=}' ends with '=' and optional whitespace."
    source := "docs: f-strings, the '=' specifier"
    status := .open
    prop := ``DebugTextKeepsEquals
    notes := "Refuted on 3.14.7, pygrammar-lex-debug-text-escaped-quote, upstream #141271, fixed " ++
      "in 3.15.2 (escapedHash_keeps). The statement quantifies over all source through the " ++
      "parser. pygrammar-lex-comment-loops states the part of it that is set_ftstring_expr." },
  { id := "pygrammar-lex-byte-col"
    pyFile := "Parser/tokenizer/helpers.c"
    pyFns := Rows.lex_byte_col
    statement := "byte_col_to_char_col adds one column per byte, except a UTF-8 continuation byte."
    source := "the comment at Parser/tokenizer/helpers.c:12-13"
    status := .proven
    prop := ``ByteColCounts
    thm := some ``byteColCounts_proven },
  { id := "pygrammar-lex-comment-loops"
    pyFile := "Parser/lexer/lexer.c"
    pyFns := Rows.lex_comment_loops
    statement := "The two loops of set_ftstring_expr agree: what the comment stripper leaves has " ++
      "no comment the scan would find, and when the scan finds none it changes nothing."
    source := "the implementation agreeing with itself, Parser/lexer/lexer.c:133-219"
    status := .proven
    prop := ``CommentLoopsAgree
    thm := some ``commentLoopsAgree_proven },
  { id := "pygrammar-lex-exact-tokens"
    pyFile := "Parser/token.c"
    pyFns := Rows.lex_exact_tokens
    statement := "The lexer's exact-token lookup, a table derived from Grammar/Tokens plus '<>', returns what the switches of _PyToken_OneChar, _PyToken_TwoChars and _PyToken_ThreeChars return for every int argument, EOF included; and every spelling in Grammar/Tokens resolves to its token."
    source := "invariant: Parser/token.c:84-250 is generated from Grammar/Tokens by Tools/build/generate_token.py"
    status := .proven
    prop := ``ExactTokensResolve
    thm := some ``exactTokensResolve_proven },
  { id := "pygrammar-lex-nextc-in-buffer"
    pyFile := "Parser/lexer/lexer.c"
    pyFns := Rows.lex_nextc_in_buffer
    statement := "For every tokenizer state with cur <= inp, one tok_nextc keeps cur <= inp."
    source := "Parser/lexer/state.h:79 'buf <= cur <= inp <= end'"
    status := .proven
    prop := ``NextcStaysInBuffer
    thm := some ``nextcStaysInBuffer_proven },
  { id := "pygrammar-lex-translate-newlines"
    pyFile := "Parser/tokenizer/helpers.c"
    pyFns := ["_PyTokenizer_translate_newlines"]
    statement := "With preserve_crlf false, translate_newlines leaves no carriage return."
    source := "invariant"
    status := .proven
    prop := ``TranslateRemovesCr
    thm := some ``translateRemovesCr_proven },
  { id := "pygrammar-lex-token-predicates"
    pyFile := "Lib/token.py"
    pyFns := []
    statement := "ISTERMINAL and ISNONTERMINAL partition the numbers; all kinds are terminal; " ++
      "only ENDMARKER is EOF."
    source := "invariant"
    status := .proven
    prop := ``TokenPredicates
    thm := some ``tokenPredicates_proven },
  { id := "pygrammar-lex-exact-type"
    pyFile := "Lib/tokenize.py"
    pyFns := []
    statement := "An OP token with an exact spelling has that spelling's token as exact_type."
    source := "Lib/tokenize.py TokenInfo.exact_type"
    status := .proven
    prop := ``ExactTypeResolves
    thm := some ``exactTypeResolves_proven },
  { id := "pygrammar-lex-normal-name-twin"
    pyFile := "Lib/tokenize.py"
    pyFns := []
    statement := "_get_normal_name and C get_normal_name agree on every name without a NUL."
    source := "Lib/tokenize.py docstring: 'Imitates get_normal_name'"
    status := .proven
    prop := ``NormalNameTwin
    thm := some ``normalNameTwin_proven },
  { id := "pygrammar-lex-cookie-twin"
    pyFile := "Lib/tokenize.py"
    pyFns := []
    statement := "detect_encoding and the compiler read the same coding cookie from any bytes."
    source := "the implementation against itself; PEP 263"
    status := .refuted
    prop := ``CookieTwin
    thm := some ``cookieTwin_refuted
    bug := some "pygrammar-lex-cookie-cr" },
  { id := "pygrammar-lex-untokenize-lossless"
    pyFile := "Lib/tokenize.py"
    pyFns := ["Untokenizer.add_whitespace", "Untokenizer.add_backslash_continuation"]
    statement := "untokenize of the tokens of a valid source tokenizes back to the same types " ++
      "and strings."
    source := "Lib/tokenize.py untokenize docstring"
    status := .refuted
    prop := ``UntokenizeLossless
    thm := some ``untokenizeLossless_refuted
    bug := some "pygrammar-lex-untokenize-continuation" },
  { id := "pygrammar-tok-transform-msg"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_transform_msg"]
    statement := "_transform_msg returns 'EOF in multi-line string' exactly when 'unterminated triple-quoted string literal' occurs in the message (case-sensitive), else the message unchanged."
    source := "Lib/tokenize.py:617-625"
    status := .proven
    prop := ``TokPy.TransformMsgSpec
    thm := some ``TokPy.transformMsgSpec_proven },
  { id := "pygrammar-tok-exact-type"
    pyFile := "Lib/tokenize.py"
    pyFns := ["TokenInfo.exact_type"]
    statement := "exact_type keeps a non-OP type; for OP it is the Grammar/Tokens number of the string when the string is one of EXACT_TOKEN_TYPES (not '<>'), else OP."
    source := "Lib/tokenize.py:55-59; Lib/token.py:86-135"
    status := .proven
    prop := ``TokPy.ExactTypeSpec
    thm := some ``TokPy.exactTypeSpec_proven },
  { id := "pygrammar-tok-normal-name"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_get_normal_name"]
    statement := "_get_normal_name lowercases the first 12 characters, maps '_' to '-', and returns 'utf-8', 'iso-8859-1' or the original name by exact and prefix matches."
    source := "Lib/tokenize.py:348-357"
    status := .proven
    prop := ``TokPy.NormalNameSpec
    thm := some ``TokPy.normalNameSpec_proven },
  { id := "pygrammar-tok-group"
    pyFile := "Lib/tokenize.py"
    pyFns := ["group", "any", "maybe"]
    statement := "group(*choices) is '(' + '|'.join(choices) + ')' for str choices, raises join's TypeError naming the position and type of the first non-str, and join's OverflowError past PY_SSIZE_T_MAX; any appends '*', maybe '?'."
    source := "Lib/tokenize.py:61-63"
    status := .proven
    prop := ``TokPy.GroupSpec
    thm := some ``TokPy.groupSpec_proven
    notes := "The OverflowError of the final concatenation near PY_SSIZE_T_MAX is not stated." },
  { id := "pygrammar-tok-prefixes"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_all_string_prefixes"]
    statement := "_all_string_prefixes holds exactly the documented string prefixes (every case and order of the valid ones, and ''), 35 in all, without repeats."
    source := "Lib/tokenize.py:86-99"
    status := .proven
    prop := ``TokPy.AllStringPrefixesSpec
    thm := some ``TokPy.allStringPrefixesSpec_proven },
  { id := "pygrammar-tok-colors"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_get_token_colors"]
    statement := "_get_token_colors reads the 19 theme attributes in source order, stops at the first that raises, and pairs each token number with the attribute the source names."
    source := "Lib/tokenize.py:510-532"
    status := .proven
    prop := ``TokPy.TokenColorsSpec
    thm := some ``TokPy.tokenColorsSpec_proven },
  { id := "pygrammar-tok-detect"
    pyFile := "Lib/tokenize.py"
    pyFns := ["detect_encoding", "_get_normal_name"]
    statement := "detect_encoding, for every readline, filename and codec registry: the filename lookup, at most two readline calls, the BOM, cookie_re and blank_re as regular-expression matches, the codec lookup, check(), every exception and message, and the number of readline calls."
    source := "Lib/tokenize.py:359-455"
    status := .proven
    prop := ``TokPy.DetectEncodingSpec
    thm := some ``TokPy.detectEncodingSpec_proven
    notes := "Also proves CheckSpec and FindCookieSpec. Limit: readline returns bytes, bytearray, str or an object of a builtin type without startswith. The codec registry is a parameter (lookup and decode results); regex semantics are in TokPyRe." },
  { id := "pygrammar-tok-detect-whole", pyFile := "Lib/tokenize.py"
    pyFns := ["detect_encoding"]
    statement := "detect_encoding(readline) whole: the body as in pygrammar-tok-detect, and its two nested functions. find_cookie(line): no match of cookie_re is None; otherwise the name is normalized and looked up: a LookupError becomes SyntaxError('unknown encoding: ' + name), raised in the handler, any other exception propagates; with no BOM the normalized name is returned; after a BOM 'utf-8' gives 'utf-8-sig' and any other name is SyntaxError('encoding problem: utf-8'). check(line, encoding): a NUL byte is SyntaxError('source code cannot contain null bytes') before anything is decoded; a UnicodeDecodeError of line.decode(encoding) becomes a SyntaxError 'invalid or missing encoding declaration' whose __context__ is the UnicodeDecodeError; any other exception propagates. With a file name each message but the first has its repr, whose own exception propagates."
    source := "Lib/tokenize.py:359-455 (check :389-399, find_cookie :401-426)"
    status := .proven, prop := ``TokPy.DetectWhole, thm := some ``TokPy.detectWhole_proven
    notes := "Limit: readline returns bytes, bytearray, str or an object of a builtin type without startswith. The codec registry is a parameter (the results of lookup and of decode). Wrong functions proven to fail (TokPyMend.lean): no cookie ever found, the name not normalized, a cookie that is not UTF-8 taken after a BOM, an unknown encoding taken for None; nothing checked, the NUL byte let through, the UnicodeDecodeError propagating." },
  { id := "pygrammar-tok-detect-noncodec"
    pyFile := "Lib/tokenize.py"
    pyFns := ["detect_encoding"]
    statement := "For a registry raising only LookupError from lookup and UnicodeDecodeError or LookupError from decode, every exception detect_encoding raises on a cookie line is a SyntaxError."
    source := "the detect_encoding docstring, Lib/tokenize.py:370-371"
    status := .refuted
    prop := ``TokPy.CookieCharsetSyntaxError
    thm := some ``TokPy.cookieCharsetSyntaxError_refuted
    bug := some "pygrammar-tokenize-detect-noncodec" },
  { id := "pygrammar-tok-cgen"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_generate_tokens_from_c_tokenizer", "_transform_msg"]
    statement := "The k-th next() of _generate_tokens_from_c_tokenizer, for every TokenizerIter: the constructor's exception untranslated, then the iterator's tokens, its StopIteration, or its first exception through the except SyntaxError clause (a non-SyntaxError unchanged, a subclass re-raised from None, an exact SyntaxError as TokenError(_transform_msg(e.msg), (e.lineno, e.offset)) from None), then StopIteration forever."
    source := "Lib/tokenize.py:627-640"
    status := .proven
    prop := ``TokPy.CGenSpec
    thm := some ``TokPy.cGenSpec_proven
    notes := "TokenizerIter is abstract; send/throw/close are out of scope." },
  { id := "pygrammar-tok-generate"
    pyFile := "Lib/tokenize.py"
    pyFns := ["generate_tokens", "_generate_tokens_from_c_tokenizer"]
    statement := "generate_tokens(readline) behaves as CGenSpec with readline as the source, no encoding and extra_tokens=True."
    source := "Lib/tokenize.py:501-507"
    status := .proven
    prop := ``TokPy.GenerateTokensSpec
    thm := some ``TokPy.generateTokensSpec_proven },
  { id := "pygrammar-tok-tokenize"
    pyFile := "Lib/tokenize.py"
    pyFns := ["tokenize", "detect_encoding", "_generate_tokens_from_c_tokenizer"]
    statement := "tokenize(readline): detect_encoding's exception at the first next(), else the ENCODING token (utf-8-sig as utf-8), then exactly the next()s of the C-tokenizer generator over rl_gen.__next__ with that encoding."
    source := "Lib/tokenize.py:473-499"
    status := .proven
    prop := ``TokPy.TokenizeSpec
    thm := some ``TokPy.tokenizeSpec_proven },
  { id := "pygrammar-tok-rlgen"
    pyFile := "Lib/tokenize.py"
    pyFns := ["tokenize"]
    statement := "rl_gen.__next__ in tokenize returns the consumed lines, then readline's results until b'', bytearray(b'') or StopIteration, propagating other exceptions, then raises StopIteration forever without calling readline."
    source := "Lib/tokenize.py:493"
    status := .proven
    prop := ``TokPy.RlGenSpec
    thm := some ``TokPy.rlGenSpec_proven },
  { id := "pygrammar-tok-escape"
    pyFile := "Lib/tokenize.py"
    pyFns := ["Untokenizer.escape_brackets"]
    statement := "escape_brackets doubles every { and } of any str, except that a { right after an N preceded by an odd run of backslashes stays single and so does the first } after it; the source's test on the characters already written (doubled braces included) agrees with this test on the input."
    source := "Lib/tokenize.py:203-224"
    status := .proven
    prop := ``TokPy.EscapeBracketsSpec
    thm := some ``TokPy.escapeBracketsSpec_proven },
  { id := "pygrammar-tok-addws"
    pyFile := "Lib/tokenize.py"
    pyFns := ["Untokenizer.add_whitespace", "Untokenizer.add_backslash_continuation"]
    statement := "For every object state and int start: add_whitespace raises ValueError('start (r,c) precedes previous end (pr,pc)') for a start before the previous end, else appends col - prev_col spaces (from column 0 on a later row) after add_backslash_continuation, which on a later row appends the reversed trailing whitespace of prev_line.rstrip('\\\\\\r\\n') and row - prev_row backslash-newlines (\\r\\n when prev_line ends with it) and resets prev_col."
    source := "Lib/tokenize.py:176-201"
    status := .proven
    prop := ``TokPy.AddWhitespaceSpec
    thm := some ``TokPy.addWhitespaceSpec_proven },
  { id := "pygrammar-tok-compat"
    pyFile := "Lib/tokenize.py"
    pyFns := ["Untokenizer.compat"]
    statement := "compat(token, iterable), for every token object (tuple, list, TokenInfo, non-subscriptable object, or any __getitem__ answering token[0] and tok[:2] with a value or an exception), every iterable and object state: token[0] first (its IndexError/TypeError/any exception ends it at once), startline = token[0] in (NEWLINE, NL); then chain([token], iterable): token without a next(), then iter(iterable) lazily (its exception after token's output), then one next() per item; per token the tok[:2] read or unpack error, ENCODING, INDENT/DEDENT (IndexError on an empty stack), the NAME/NUMBER trailing space, the STRING-after-STRING space, the f-/t-string depth, the indent at a line start, bracket escaping of FSTRING_MIDDLE/TSTRING_MIDDLE, the space between repeated braces inside an f-/t-string and between adjacent strings; stopping at the first exception or the iterator's end."
    source := "Lib/tokenize.py:273-324"
    status := .proven
    prop := ``TokPy.CompatSpec
    thm := some ``TokPy.compatSpec_proven
    notes := "Values read from a token are an int (tok[0], toknum) and a str (tokval); __getitem__ and the iterator do not touch the Untokenizer; the iterator is any finite or exception-ending one." },
  { id := "pygrammar-tok-untokenize-method"
    pyFile := "Lib/tokenize.py"
    pyFns := ["Untokenizer.untokenize"]
    statement := "Untokenizer.untokenize, for every iterable and object state: iter() errors before any next(); then each token costs one next() and is handed to compat if it has 2 items, fails to unpack unless it has 5, sets encoding (ENCODING), ends the loop (ENDMARKER), pushes or pops the indent stack (INDENT, DEDENT moving prev to its end, IndexError if empty), or is written after add_whitespace with the start-of-line indent and the f-/t-string middle escaping and end-column shift; the result is ''.join(tokens), with the object state and the number of next() calls."
    source := "Lib/tokenize.py:226-271"
    status := .proven
    prop := ``TokPy.UntokenizeMethodSpec
    thm := some ``TokPy.untokenizeMethodSpec_proven },
  { id := "pygrammar-tok-untokenize"
    pyFile := "Lib/tokenize.py"
    pyFns := ["untokenize", "Untokenizer.__init__"]
    statement := "untokenize(iterable) runs Untokenizer.untokenize on Untokenizer() (no tokens, prev_row 1, prev_col 0, prev_type None, prev_line '', encoding None), propagates its exception, and returns the str, or out.encode(encoding) (bytes or its exception) when an ENCODING token set one."
    source := "Lib/tokenize.py:327-345; Lib/tokenize.py:168-174"
    status := .proven
    prop := ``TokPy.UntokenizeModSpec
    thm := some ``TokPy.untokenizeModSpec_proven
    notes := "str.encode is a parameter (the difftest feeds CPython's answers)." },
  { id := "pygrammar-tok-repr"
    pyFile := "Lib/tokenize.py"
    pyFns := ["TokenInfo.__repr__"]
    statement := "repr(TokenInfo) for every int type, str string and line, and int-pair positions: KeyError(type) when type is not a value in Lib/token.py, else 'TokenInfo(type=<n> (<NAME>), string=<repr>, start=(a, b), end=(c, d), line=<repr>)'; the names agree with Grammar/Tokens."
    source := "Lib/tokenize.py:49-52; Lib/token.py:7-83"
    status := .proven
    prop := ``TokPy.TokenInfoReprSpec
    thm := some ``TokPy.tokenInfoReprSpec_proven
    notes := "str repr is UnicodeObj.unicodeRepr (Objects/unicodeobject.c unicode_repr)." },
  { id := "pygrammar-tok-open"
    pyFile := "Lib/tokenize.py"
    pyFns := ["open", "detect_encoding"]
    statement := "tokenize.open(filename), for every builtins.open, buffer, codec registry and TextIOWrapper: builtins.open(filename, 'rb') errors propagate; then detect_encoding(buffer.readline), buffer.seek(0), TextIOWrapper(buffer, encoding, line_buffering=True) and text.mode = 'r' in order, returning the wrapper; the first exception (any BaseException) closes the buffer and is re-raised unchanged, or close()'s own exception propagates with it as __context__."
    source := "Lib/tokenize.py:458-471"
    status := .proven
    prop := ``TokPy.OpenSpec
    thm := some ``TokPy.openSpec_proven
    notes := "builtins.open, seek, close, TextIOWrapper and the mode assignment are fallible callbacks." },
  { id := "pygrammar-tok-format"
    pyFile := "Lib/tokenize.py"
    pyFns := ["_format_tokens", "_get_token_colors", "TokenInfo.exact_type"]
    statement := "_format_tokens(tokens, color=, exact=), a generator, for every get_theme, theme attribute reads (str or raise), iterable and flags, by its k-th next(): get_theme(force_no_color=not color), theme.syntax, theme.tokenize, _get_token_colors and iter(tokens) run at the first next() and the first to raise ends it; each line reads t.position/t.delimiter four times, s.reset, tok_name[exact_type if exact else type] (KeyError), s.reset again, and is the colored range, ' ' * (20 - len(visible range)), the color (s.reset when the type has none), the name and repr(string) padded to 15; a failing line or the iterator's end ends the generator."
    source := "Lib/tokenize.py:535-556"
    status := .proven
    prop := ``TokPy.FormatTokensSpec
    thm := some ``TokPy.formatTokensSpec_proven
    notes := "_colorize.get_theme is a parameter; send/throw/close out of scope." },
  { id := "pygrammar-tok-main", pyFile := "Lib/tokenize.py", pyFns := ["_main"]
    statement := "_main(args), whole body, for every world and list of arguments: after parse_args (filename, -e/--exact, -h), a file named by a non-empty argument is opened 'rb', all its tokens made, and closed whatever happens; else the tokens come from sys.stdin.readline. The lines of _format_tokens(color=True, exact=) are printed one by one. The first class that fits decides about an exception: IndentationError and TokenError write file:line:column: error: message, SyntaxError file: error: text, OSError error: text, each then a newline in a second write to sys.stderr, and SystemExit(1); KeyboardInterrupt prints interrupted; another Exception writes unexpected error: text and is raised again; the rest goes on."
    source := "Lib/tokenize.py:559-615; Lib/argparse.py:2148-2504, :2536-2958", status := .proven
    prop := ``TokMain.MainLaw, thm := some ``TokMain.mainLaw_proven
    notes := "The statement also gives the namespace of [], [f], [f, g, ...], [-e], [-e, f] and [f, -e]. The tokenizers and _format_tokens are calls that give or raise anything. argparse is the mirror of CoreLibs/Cli/Argparse.lean for this parser (abbreviations, -xyz chains, '=' arguments, --, negative numbers, mutual exclusion, conversions and their messages); int(), float(), \\d, difflib's suggestion and the layout of usage and help stay parameters. No other function satisfies the statement. Difftest difftest/climain_diff.py replays recorded runs in which any operation may raise. Limits: import argparse does not fail, gettext gives the English messages, args is None or a list of exact str, err.args is a tuple, __exit__ of the file is false." },
  { id := "pygrammar-tok-main-wrong", pyFile := "Lib/tokenize.py", pyFns := ["_main"]
    statement := "Not _main: an OSError that names the file, an unknown exception ending in exit code 1, KeyboardInterrupt going on, exact types always, lines made ahead of the print, several files accepted."
    source := "Lib/tokenize.py:559-615", status := .proven
    prop := ``TokMain.MainWrong, thm := some ``TokMain.mainWrong_proven
    notes := "Each is refuted on one command line." },
  { id := "pygrammar-tok-compile", pyFile := "Lib/tokenize.py", pyFns := ["_compile"]
    statement := "_compile(e), positional or by name, on every cache it can have: an unhashable e raises and counts nothing; a cached e gives the stored object, counts a hit, makes it the newest and does not call re.compile; otherwise a miss is counted and re.compile(e, re.UNICODE), flags 32, is called: its exception goes up and is not stored, its result is stored, in place of the least recently used entry when there are 128. A call with other arguments raises for the first unhashable one, else counts a miss and is a TypeError."
    source := "Lib/tokenize.py:101-103; Modules/_functoolsmodule.c:1589-1617", status := .proven
    prop := ``TokCompile.CompileLaw, thm := some ``TokCompile.compileLaw_proven
    notes := "The decorator is the C lru_cache of CoreLibs/Functools (lruCallC, maxsize 128, typed False); re.compile is a parameter, any function of the argument and the flags. Limits: it does not call _compile again and its outcome does not depend on the time of the call; == and hash of the argument run no code that changes the cache, as for exact str and bytes. Refuted: flags 0, no cache, maxsize 1, an unbounded cache. Difftest climain_diff.py area compile: calls, cache_info() and the arguments of re.compile." }
]

end PyLean.PyGrammar.Lexer
