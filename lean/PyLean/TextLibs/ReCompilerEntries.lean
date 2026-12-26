import PyLean.Registry
import PyLean.TextLibs.ReCompilerWrong

/-! The registry entries of seven helpers of `Lib/re/_compiler.py` with their exact results (ReParts.lean, ReOptExact.lean,
ReInfoExact.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Re

def reCompilerTests : String := "Difftest re.parts (ReParts in difftest/textlibs_diff.py, RE_PARTS=1): the helper called by itself. The older entries of this row stay as consequences and do not credit it."

def reCompilerEntries : List Entry := [
  { id := "textlibs-re-combine-flags-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_combine_flags"]
    statement := "_combine_flags(flags, add_flags, del_flags, TYPE_FLAGS) for ints of any size and sign, and any TYPE_FLAGS: the result is the one int whose bit i, for every i in two's complement, is set exactly when del_flags does not have it and either add_flags has it, or flags has it and it is not a bit of TYPE_FLAGS while add_flags shares some bit with TYPE_FLAGS. The version that the other models use is equal to it for flags below 2^16."
    source := "Lib/re/_compiler.py:33-37", status := .proven
    prop := ``CombineFlagsExact, thm := some ``combineFlagsExact_proven
    notes := "ReParts.lean combineFlagsE mirrors &, | and ~ on Python ints. combine_unique: no other function satisfies the statement. Wrong functions rejected in ReCompilerWrong.lean: combineKeep, combineClear, combineLate. Limit: arguments are ints (the parser passes ints), not objects with their own & and |. " ++ reCompilerTests },
  { id := "textlibs-re-mk-bitmap-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_mk_bitmap"]
    statement := "_mk_bitmap(bits, c) for bytes of any length and values, and any int c. For len(bits) = n*c with c > 0: exactly n words, bit j of word k being whether bits[k*c+j] is not 0 and no other bit being set. When c > 0 does not divide len(bits): ValueError \"invalid literal for int() with base 2: b''\" if len(bits) > c, and if len(bits) < c the one word of the first c - len(bits) bytes, because the last slice starts at a negative index. c = 0 is ValueError 'range() arg 3 must not be zero' and c < 0 gives []."
    source := "Lib/re/_compiler.py:399-403", status := .proven
    prop := ``BitmapExact, thm := some ``bitmapExact_proven
    notes := "ReParts.lean mkBitmapE mirrors translate, the reversal, the range and the slices with negative ends. bitmap_unique: no other function satisfies the statement. Wrong functions rejected: bitmapMsb, bitmapBack, bitmapShort (the short last word of the earlier model). Its second half: for 32 bits a word and a multiple of 32, all that the callers pass, it is the version that the other models use. Limits: bits is a bytes or bytearray and _int is int. " ++ reCompilerTests },
  { id := "textlibs-re-bytes-to-codes-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_bytes_to_codes"]
    statement := "_bytes_to_codes(b) for bytes of any length: for a multiple of 4 exactly len(b)/4 words, word k being b[4k] + 256*b[4k+1] + 65536*b[4k+2] + 16777216*b[4k+3]; for any other length TypeError 'memoryview: length is not a multiple of itemsize'. Little-endian build."
    source := "Lib/re/_compiler.py:405-410", status := .proven
    prop := ``BytesToCodesExact, thm := some ``bytesToCodesExact_proven
    notes := "ReParts.lean bytesToCodesE, with the cast that fails and the two asserts (which hold: CODESIZE and sizeof(unsigned int) are 4). codes_unique: no other function satisfies the statement. Wrong functions rejected: codesBig, codesDrop, codesBytes. Limits: b is a bytes; a big-endian build gives the bytes of each word in the other order. " ++ reCompilerTests },
  { id := "textlibs-re-compile-charset-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_compile_charset"]
    statement := "_compile_charset(charset, flags, code) for every list of items, flags and list code: when no item is refused, exactly these words are added to code: NEGATE 21; LITERAL 16, c; RANGE 22 and RANGE_UNI_IGNORE 42, lo, hi; CHARSET 9 and BIGCHARSET 10, then their words; CATEGORY 8 and the category, which is its own number without LOCALE and UNICODE, 10 more with UNICODE alone, and with LOCALE 8 and 9 for \\w and \\W and unchanged for the others below 8; and one 0 (FAILURE) at the end. The first refused item raises, with the words of the items before it and its operator left in code: PatternError 'internal: unsupported set operator NAME' for any other operator, KeyError(NAME) for a constant of 8 or more as category with LOCALE or UNICODE."
    source := "Lib/re/_compiler.py:221-246; Lib/re/_constants.py:187-207", status := .proven
    prop := ``CompileCharsetExact, thm := some ``compileCharsetExact_proven
    notes := "ReParts.lean compileCharsetE. charset_unique: no other function satisfies the statement. Wrong functions rejected: charsetOpen (no FAILURE), charsetUni (UNICODE asked before LOCALE), charsetUndo (code put back on a raise), charsetSkip (refused items skipped). Its second half: for the items that _optimize_charset gives, it never raises and adds what the other models use. Limits: flags is an int >= 0, each av has the shape of its operator, code is a list. " ++ reCompilerTests },
  { id := "textlibs-re-optimize-charset-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_optimize_charset"]
    statement := "_optimize_charset(charset, iscased, fixup, fixes), the exact pair (list, hascased), for every list of items (NEGATE anywhere) and with or without a fixup. The items in order mark code points: a LITERAL its fixup and the fixes of that, a RANGE the same for each of its characters, those from the first above 0xffff on excepted, in which case the literal fixup(c), or the range (as RANGE_UNI_IGNORE when there are fixes), is kept; other items are kept as they are. A category whose complement is kept already ends it with ([NEGATE], False), or ([], False) after a NEGATE. Else, with at most two maximal runs of marked code points, the result is the NEGATEs, a LITERAL or RANGE for each run in order, and the kept items, provided something is cased or this is shorter than charset, and charset itself if not; with three runs or more it is the NEGATEs, one CHARSET with one bit for each of 256 code points, or, once a code point of 256 or above was met, one BIGCHARSET (the number of different chunks of 256 bits, the 256 chunk numbers as bytes in order of first use, the different chunks), and the kept items. hascased is True when iscased holds for the fixup of a literal or for a character of a range, or when a range is kept under a fixup."
    source := "Lib/re/_compiler.py:248-395", status := .proven
    prop := ``OptimizeCharsetExact, thm := some ``optimizeExact_proven
    notes := "ReCompile.lean optimizeCharset mirrors the loop with its bytearray, the growth to 65536 and the retry on IndexError, the search for runs, and the chunking; expected in ReOptExact.lean is the closed form. Second fixup of a literal that finds the map too short: seeLit. optimize_unique: no other function satisfies the statement. Wrong functions rejected: optNone (identity), optAll, optCased, optLazy. Limits: fixup, iscased and fixes are total and pure and are given together, as _compile gives the functions of _sre; code points are ints >= 0; categories are the six of the parser (CH_NEGATE of others is not modelled); that the result can be the same list object as charset is not modelled. " ++ reCompilerTests },
  { id := "textlibs-re-simple-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_simple"]
    statement := "_simple(p) is True exactly for a pattern of one item that is a LITERAL, NOT_LITERAL, ANY or IN, or a group that does not capture around such a pattern, to any depth; it is False for the empty pattern, for two items or more, for a group that captures, and for every other single item."
    source := "Lib/re/_compiler.py:412-419", status := .proven
    prop := ``SimpleExact, thm := some ``simpleExact_proven
    notes := "UnitPat in ReInfoExact.lean says which patterns; simple_unique: no other function satisfies the statement. Wrong functions rejected: simpleNever, simpleCapture, simpleOne, simpleGroup. Limits: p is a tree that the parser can build, and nesting beyond the recursion limit (RecursionError) is not modelled. " ++ reCompilerTests },
  { id := "textlibs-re-compile-info-exact", pyFile := "Lib/re/_compiler.py", pyFns := ["_compile_info"]
    statement := "_compile_info(code, pattern, flags) for every width (lo, hi), pattern, flags and list code never raises, and adds exactly these words, M being MAXCODE = 2^32 - 1. For lo == 0: 14 (INFO), 4, 0, 0, min(hi, M). Else, unless flags has both IGNORECASE and LOCALE, with P the literal prefix of the pattern: if P is not empty, 14, the skip 2*len(P) + 6, the mask 3 when P is the whole pattern without a group and else 1, min(lo, M), min(hi, M), len(P), the prefix skip (len(P) for None), P and its overlap table, P being cut to M characters first when lo >= M; if P is empty and the charset prefix, optimized, is neither empty nor [NEGATE], 14, the skip len(W) + 4, the mask 4, min(lo, M), min(hi, M) and W, the words of that charset. In every other case 14, 4, 0, min(lo, M), min(hi, M)."
    source := "Lib/re/_compiler.py:525-585", status := .proven
    prop := ``CompileInfoExact, thm := some ``compileInfoExact_proven
    notes := "ReInfoExact.lean compileInfoE mirrors the body with the placeholder for the skip, its patch, the assert (optimize_uncased: it holds) and prefix[:MAXCODE]. The prefix, the charset prefix, the optimized set, its words and the table are the functions of textlibs-re-literal-prefix-law, textlibs-re-charset-prefix-law, textlibs-re-optimize-charset-exact, textlibs-re-compile-charset-exact and textlibs-re-overlap-table-law. info_unique: no other function satisfies the statement. Wrong functions rejected: infoSkip1, infoSkip0, infoWide, infoPart, infoNoTable; info_runs has runs. Its second half: with a prefix of at most M characters it is the version that _code uses. Limits: getwidth is given by its result, two ints >= 0; flags is an int >= 0; the tree is one that the parser can build. " ++ reCompilerTests }
]

end PyLean.TextLibs
