import PyLean.Registry
import PyLean.PyIO.NlWrong

/-! Registry entries for the newline code of `Modules/_io/textio.c` (NlLine.lean, NlDecObj.lean). -/

namespace PyLean.PyIO

open PyLean PyLean.Registry

def nlEntries : List Entry := [
  { id := "pyio-find-control-char", pyFile := "Modules/_io/textio.c", pyFns := ["find_control_char"]
    statement := "find_control_char(kind, s, end, ch), for every text, kind, start up to the end, and character: every read is in the text or its closing NUL, the loop ends, and the result is the first ch from s on, before the end, or NULL when there is none. With one exception that no caller reaches: for ch = 0 in a text of two or four bytes a character without a NUL of its own, the result is the end instead of NULL."
    source := "Modules/_io/textio.c:2185-2201; invariant: no read out of bounds", status := .proven
    prop := ``NlC.FindControlCharHolds, thm := some ``NlC.findControlCharHolds_proven
    notes := "NlLine.lean, NlLineProps.lean. One byte a character: memchr; otherwise the loop, by index. Hypothesis: ch < 256 for one byte a character, which the function asserts (:2189). Only the first ch, or that there is none, satisfies the statement (findControlChar_unique). Wrong functions refuted (NlWrong.lean): always NULL, the last ch, the start ignored, the end for NULL, always \\n. Difftest: pyio_nlobj_diff.py, which compiles this function's text." },
  { id := "pyio-find-line-ending", pyFile := "Modules/_io/textio.c", pyFns := ["_PyIO_find_line_ending", "find_control_char"]
    statement := "_PyIO_find_line_ending, for every text and kind, translated, universal or with a readnl: every read is in the text or its closing NUL and the loops end. When a line ending starts somewhere (\\n if translated; \\n, \\r\\n or a \\r alone in universal mode; readnl otherwise), the result is the end of the first one, and *consumed is not written. When none does, the result is -1, and *consumed is the length, but for a readnl of n characters it is the first place among the last n - 1 that has readnl's first character, if there is one. So whatever text comes next, no line ending of the two together starts before *consumed."
    source := "Modules/_io/textio.c:2203-2287; its callers' use of *consumed (_textiowrapper_readline, :2290-2446)", status := .proven
    prop := ``NlC.FindLineEndingHolds, thm := some ``NlC.findLineEndingHolds_proven
    notes := "NlLine.lean, NlLineProps.lean. Hypothesis: outside the two modes readnl is not empty and has characters 1 to 255 only; validate_newline (:912-923) lets only \\n, \\r and \\r\\n through. In universal mode a \\r at the end is a whole line ending: the decoder never ends a chunk with one (pyio-nldec-decode-any). The first conjunct fixes the function (findLineEnding_unique). Wrong functions refuted (NlWrong.lean): never found, *consumed always the length, one short for every two-character readnl, or written on success, \\r\\n cut in two, only the first character of readnl compared, the end without the line ending. Difftest: pyio_nlobj_diff.py, which compiles this function's text." },
  { id := "pyio-nldec-decode-any", pyFile := "Modules/_io/textio.c"
    pyFns := ["_PyIncrementalNewlineDecoder_decode", "check_decoded"]
    statement := "io.IncrementalNewlineDecoder.decode(input, final), for every wrapped decoder, input, final and state. Before __init__ it is ValueError('IncrementalNewlineDecoder.__init__() not called'). Then the wrapped decoder's decode(input, bool(final)) is called, once; it can be any code, change this object, or raise, which goes out; with None the input itself is taken. Anything but a str is TypeError(\"decoder should return a string result, not '<type name, cut at 200>'\"). A pending \\r is put in front when final is true or the text is not empty, and is then no longer pending; when final is false a last \\r is held back and is pending. The kinds of newline in what is left are added to those seen, a \\r\\n as one. The result is that text, with \\r\\n and \\r replaced by \\n when translate is set: the very object that was given when nothing was put in front, held back or run through the translation, which runs when a byte of the text is 13 or a \\r or \\r\\n was seen before; otherwise a str made here. No read or write is out of bounds and the loops end. When one of the four allocations fails it is a MemoryError: pendingcr keeps what was done to it before, and the kinds seen are not changed."
    source := "Modules/_io/textio.c:300-320, :328-519; Lib/_pyio.py:1973-1977 (docstring)", status := .proven
    prop := ``NlC.DecodeHolds, thm := some ``NlC.decodeHolds_proven
    notes := "NlDecObj.lean, NlDecSpec.lean, NlDecProof.lean. An object is an identity; the wrapped decoder is any function of the whole state. The statement fixes the function (nlDecode_unique). Type invariant: a str has the smallest kind for its characters. Wrong functions refuted (NlWrong.lean): the input returned, no ValueError, any object taken for a str, a pending \\r lost, a last \\r let out, the kinds not recorded, no translation, final not passed on, the state from before the call used, always a new str, a failed allocation ignored. Difftest: pyio_nlobj_diff.py. The allocation failures were smoke-tested on 3.15.2 with _testcapi.set_nomemory." },
  { id := "pyio-nldec-decode-twins", pyFile := "Modules/_io/textio.c"
    pyFns := ["_PyIncrementalNewlineDecoder_decode", "IncrementalNewlineDecoder.decode"]
    statement := "With a wrapped decoder that is None and enough memory, io.IncrementalNewlineDecoder.decode and the one of _pyio give the same text for every str, final, translate, pendingcr and kinds seen, and leave the same pendingcr and kinds seen."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``NlC.DecodeTwins, thm := some ``NlC.decodeTwins_proven
    notes := "The mirrors are nlDecode (NlDecObj.lean) and NP.decode (Newline.lean). So pyio-nldec-chunks holds for the C class too." }
]

end PyLean.PyIO
