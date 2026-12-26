import PyLean.Registry
import PyLean.TextLibs.QuopriMain
import PyLean.TextLibs.QuopriStrings
import PyLean.TextLibs.QuopriWrong
import PyLean.TextLibs.QuopriDiff

/-! The registry entries of `Lib/quopri.py` for its bodies (QuopriSpec.lean) and their exact results (QuopriLaws.lean,
QuopriFiles.lean, QuopriStrings.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Quopri.Any PyLean.TextLibs.Quopri.Any.Tape

/-- What the statements leave out. -/
def quopriLimits : String := "Limits: assert runs (no -O), the module globals do not change during a call, and __release_buffer__ is not modelled; the fuel of a loop bounds its passes and is never a Python outcome."

def quopriTests : String := "Difftest quopri.any (QuopriAny in difftest/textlibs_diff.py): the function on scripted objects and files whose operations log, raise, return odd values and change other arguments, comparing outcome, log and memory."

def quopriEntries : List Entry := [
  { id := "textlibs-quopri-needsquoting-body", pyFile := "Lib/quopri.py", pyFns := ["needsquoting"]
    statement := "needsquoting, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/quopri.py:19-32", status := .proven
    prop := ``NeedsquotingBody, thm := some ``needsquotingBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; needsquoting_unique: no other function satisfies the statement. Wrong functions rejected: wrongNeedsquoting in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-needsquoting-law", pyFile := "Lib/quopri.py", pyFns := ["needsquoting"]
    statement := "needsquoting(c, q, h) for every byte c: a space or tab gives the object q, '_' the object h, and any other byte a bool, True for '=', for bytes below 32 (CR and LF included) and above 126. A bytes of another length: b'' and b' \\t' give q, the rest is True unless its first byte is 32 to 125. Any other built-in type is AssertionError."
    source := "Lib/quopri.py:19-32; docs: quopri", status := .proven
    prop := ``NeedsquotingLaw, thm := some ``needsquotingLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-quote-body", pyFile := "Lib/quopri.py", pyFns := ["quote"]
    statement := "quote, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/quopri.py:34-38", status := .proven
    prop := ``QuoteBody, thm := some ``quoteBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; quote_unique: no other function satisfies the statement. Wrong functions rejected: wrongQuote in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-quote-law", pyFile := "Lib/quopri.py", pyFns := ["quote"]
    statement := "quote(c) for every byte is '=' and its two digits in 0123456789ABCDEF; a bytes of another length and any other built-in type are AssertionError."
    source := "Lib/quopri.py:34-38; docs: quopri", status := .proven
    prop := ``QuoteLaw, thm := some ``quoteLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-encode-body", pyFile := "Lib/quopri.py", pyFns := ["encode"]
    statement := "encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result. With binascii and without, for any input and output."
    source := "Lib/quopri.py:42-99", status := .proven
    prop := ``EncodeBody, thm := some ``encodeBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongEncode and wrongEncodeLines in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-encode-py-law", pyFile := "Lib/quopri.py", pyFns := ["encode"]
    statement := "The pure-Python encode on a file whose readline gives bytes lines and then b'' or an exception, and whose write may raise at any call: the calls of write, in order, are exactly encItems: each line coded byte by byte, cut into pieces of 75 characters with '=' and a newline, a space, tab or lone '.' at the end of a piece quoted, every line but the last ended by a newline and the last as it was. They stop at the first write that raises; the last line is not written when readline raises; the outcome is that exception or None."
    source := "Lib/quopri.py:42-99; docs: quopri", status := .proven
    prop := ``EncodeFileLaw, thm := some ``encodeFileLaw_proven
    notes := "Precondition LineFile: what the statement calls a file, with any lines (bytes below 256) and any failures; the two BytesIO of encodestring satisfy it (bytesIO_file). fuel only has to exceed the sizes. Difftest quopri.law_encode_py runs the right-hand side against CPython. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-encode-c-law", pyFile := "Lib/quopri.py", pyFns := ["encode"]
    statement := "encode with binascii, for any files: if input.read() raises, that is the outcome and nothing is written; if it gives bytes, there is one write, of b2a_qp of them in text mode, whose outcome is that of encode; any other built-in type is TypeError with nothing written."
    source := "Lib/quopri.py:42-99; docs: quopri", status := .proven
    prop := ``EncodeAccelLaw, thm := some ``encodeAccelLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-encodestring-body", pyFile := "Lib/quopri.py", pyFns := ["encodestring"]
    statement := "encodestring, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result. With binascii and without."
    source := "Lib/quopri.py:101-108", status := .proven
    prop := ``EncodestringBody, thm := some ``encodestringBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; encodestring_unique: no other function satisfies the statement. Wrong functions rejected: wrongEncodestring in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-encodestring-law", pyFile := "Lib/quopri.py", pyFns := ["encodestring"]
    statement := "encodestring(s, quotetabs=False, header=False) for every s with a buffer and flags of built-in types: with binascii b2a_qp of its bytes in text mode, without it what the pure-Python encode writes for its lines, joined (encItems). A value of any other built-in type is TypeError, but None gives b'' without binascii."
    source := "Lib/quopri.py:101-108; docs: quopri", status := .proven
    prop := ``EncodestringLaw, thm := some ``encodestringLaw_proven
    notes := "Buffer bytes are below 256. Difftest quopri.law_encodestring runs the right-hand side of the pure-Python part against CPython. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-decode-body", pyFile := "Lib/quopri.py", pyFns := ["decode"]
    statement := "decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result. With binascii and without, for any input and output."
    source := "Lib/quopri.py:112-151", status := .proven
    prop := ``DecodeBody, thm := some ``decodeBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongDecode in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-decode-py-law", pyFile := "Lib/quopri.py", pyFns := ["decode"]
    statement := "The pure-Python decode on a file whose readline gives bytes lines and then b'' or an exception, and whose write may raise at any call: the calls of write, in order, are exactly decItems: spaces, tabs and CR before a newline dropped, '_' a space with header, '==' one '=', '=' and two hexadecimal digits a byte, any other '=' itself, lines joined over a soft break, and the rest without a newline written at the end unless readline raised. They stop at the first write that raises; the outcome is that exception or None."
    source := "Lib/quopri.py:112-151; docs: quopri", status := .proven
    prop := ``DecodeFileLaw, thm := some ``decodeFileLaw_proven
    notes := "Precondition LineFile: what the statement calls a file, with any lines (bytes below 256) and any failures; the two BytesIO of encodestring satisfy it (bytesIO_file). fuel only has to exceed the sizes. Difftest quopri.law_decode_py runs the right-hand side against CPython. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-decode-c-law", pyFile := "Lib/quopri.py", pyFns := ["decode"]
    statement := "decode with binascii, for any files: if input.read() raises, that is the outcome and nothing is written; if it gives bytes or an ASCII str, there is one write, of a2b_qp of it, whose outcome is that of decode; a non-ASCII str is ValueError and any other built-in type TypeError, with nothing written."
    source := "Lib/quopri.py:112-151; docs: quopri", status := .proven
    prop := ``DecodeAccelLaw, thm := some ``decodeAccelLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-decodestring-body", pyFile := "Lib/quopri.py", pyFns := ["decodestring"]
    statement := "decodestring, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result. With binascii and without."
    source := "Lib/quopri.py:153-160", status := .proven
    prop := ``DecodestringBody, thm := some ``decodestringBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; decodestring_unique: no other function satisfies the statement. Wrong functions rejected: wrongDecodestring in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-decodestring-law", pyFile := "Lib/quopri.py", pyFns := ["decodestring"]
    statement := "decodestring(s, header=False) for every s with a buffer and a header of a built-in type: with binascii a2b_qp of its bytes, without it what the pure-Python decode writes for its lines, joined (decItems). With binascii an ASCII str is its characters and another str a ValueError; without, a str is a TypeError; any other built-in type is a TypeError, but None gives b'' without binascii."
    source := "Lib/quopri.py:153-160; docs: quopri", status := .proven
    prop := ``DecodestringLaw, thm := some ``decodestringLaw_proven
    notes := "Buffer bytes are below 256. Difftest quopri.law_decodestring runs the right-hand side of the pure-Python part against CPython. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-ishex-body", pyFile := "Lib/quopri.py", pyFns := ["ishex"]
    statement := "ishex, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/quopri.py:165-168", status := .proven
    prop := ``IshexBody, thm := some ``ishexBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; ishex_unique: no other function satisfies the statement. Wrong functions rejected: wrongIshex in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-ishex-law", pyFile := "Lib/quopri.py", pyFns := ["ishex"]
    statement := "ishex(c) for every byte: True for 0-9, a-f and A-F, False for the rest. Of another length: True exactly when the first byte is a digit other than 9, f and F. Any other built-in type is AssertionError."
    source := "Lib/quopri.py:165-168; docs: quopri", status := .proven
    prop := ``IshexLaw, thm := some ``ishexLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-unhex-body", pyFile := "Lib/quopri.py", pyFns := ["unhex"]
    statement := "unhex, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/quopri.py:170-184", status := .proven
    prop := ``UnhexBody, thm := some ``unhexBody_proven
    notes := "Mirror and statement in QuopriEff.lean and QuopriSpec.lean; unhex_unique: no other function satisfies the statement. Wrong functions rejected: wrongUnhex in QuopriWrong.lean. " ++ quopriLimits ++ " " ++ quopriTests },
  { id := "textlibs-quopri-unhex-law", pyFile := "Lib/quopri.py", pyFns := ["unhex"]
    statement := "unhex(b) for bytes of any length: if all are hexadecimal digits of either case, the number with those digits; otherwise AssertionError with the text 'non-hex digit ' and the repr of the first byte that is none."
    source := "Lib/quopri.py:170-184; docs: quopri", status := .proven
    prop := ``UnhexLaw, thm := some ``unhexLaw_proven
    notes := "Closed forms checked against python3 3.15.2. Arguments that are not of exact built-in types are in the -body entry." },
  { id := "textlibs-quopri-string-round-trip", pyFile := "Lib/quopri.py", pyFns := ["encodestring", "decodestring"]
    statement := "With binascii, decodestring(encodestring(d, quotetabs, header), header) == d for all bytes d without CRLF and all flags."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``StringRoundTrip, thm := some ``stringRoundTrip_proven
    notes := "With CRLF in the data it is false: textlibs-binascii-qp-round-trip-broad." },
  { id := "textlibs-quopri-main-body", pyFile := "Lib/quopri.py", pyFns := ["main"]
    statement := "main(), whole body, for every world: the options of sys.argv[1:] by getopt 'td'; an error sets sys.stdout = sys.stderr, prints the message and three usage lines and is SystemExit(2), and so, with its own line, is -t with -d. The files, '-' when there are none, go in turn through decode (-d) or encode with tabs (-t) to sys.stdout.buffer; '-' is stdin and stays open, a file is closed whatever happens. An OSError of open writes the line (file: can't open (error)) to sys.stderr, the loop goes on, and main ends in SystemExit(1). Any other exception of a step is the outcome."
    source := "Lib/quopri.py:188-230; Lib/getopt.py:49-92, :155-180, :204-228", status := .proven
    prop := ``QuopriMain.MainLaw, thm := some ``QuopriMain.mainLaw_proven
    notes := "encode and decode are the bodies of textlibs-quopri-encode-body and -decode-body, with and without binascii. getopt is a mirror with its own law in the statement. No other function satisfies the statement. Limits: the imports do not fail, gettext gives the English messages, sys.argv is a list of str, print of the GetoptError prints its message, a2b_qp and b2a_qp of the module do not change while main runs. Difftest difftest/climain_diff.py replays recorded runs in which any operation may raise. " },
  { id := "textlibs-quopri-main-wrong", pyFile := "Lib/quopri.py", pyFns := ["main"]
    statement := "Not main: -t with -d decoding, nothing read without files, a later good file setting the exit code back, an exit code that counts files, every exception of open reported, -t ignored."
    source := "Lib/quopri.py:188-230", status := .proven
    prop := ``QuopriMain.MainWrong, thm := some ``QuopriMain.mainWrong_proven
    notes := "Each is refuted on one command line." }
]

end PyLean.TextLibs
