import PyLean.Registry
import PyLean.UnicodeObj.CodecUtf8Dec

/-! Registry entries for the 3.15.2 UTF-8 codec against the Unicode Standard's tables
(CodecUtf8Spec.lean, CodecUtf8Dec.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def utf8Entries : List Entry := [
  { id := "unicodeobj-codec-utf8-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8_impl"]
    statement := "For every byte string, final flag and error handler (standard or a user function), the UTF-8 decoder writes exactly the longest prefix that is UTF-8 (Table 3-6) of scalar values; then it stops and reports the bytes consumed when nothing is left, or (final=False) only an incomplete sequence or ED followed by A0..BF; otherwise it calls the handler once with start at the end of that prefix, and end and reason from Table 3-7: one byte that starts no row is 'invalid start byte', the maximal subpart (D93b) followed by a byte is 'invalid continuation byte', and the incomplete sequence at the end is 'unexpected end of data'; and it resumes where the handler says. The inline ignore, replace and surrogateescape give what the registered handlers give for that call."
    source := "The Unicode Standard §3.9 D92, D93b, Table 3-6, Table 3-7 and the U+FFFD substitution of maximal subparts; unicodeobject.c:5219-5239; codecs docs: stateful decoding"
    status := .proven, prop := ``Utf8DecodeExact, thm := some ``utf8DecodeExact_proven
    notes := "Smoke-tested on 3.15.2 before proving: 200k random inputs times both final values for strict (start, end, reason, consumed), and 60k with a recording handler (the first call's start, end, reason)." },
  { id := "unicodeobj-codec-utf8-decode-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8_impl"]
    statement := "With the strict handler the UTF-8 decoder raises UnicodeDecodeError('utf-8', input, start, end, reason) for exactly the first error of unicodeobj-codec-utf8-decode-exact, and otherwise returns the decoded prefix and the bytes consumed."
    source := "The Unicode Standard §3.9 D93b, Table 3-7; codecs docs: strict"
    status := .proven, prop := ``Utf8DecodeStrict, thm := some ``utf8DecodeStrict_proven },
  { id := "unicodeobj-codec-utf8-decode-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8_impl"]
    statement := "At each error of the UTF-8 decoder: ignore drops the bytes of the error, replace writes one U+FFFD for them, surrogateescape writes U+DC00+x for each byte x, backslashreplace writes \\xhh for each byte, and all four go on after the error; surrogatepass writes the surrogate when the next three bytes are Table 3-6 applied to a surrogate code point and goes on after them, and raises the UnicodeDecodeError otherwise; xmlcharrefreplace and namereplace raise TypeError. Applied again at the position where decoding goes on, this gives the whole output."
    source := "codecs docs: error handlers; The Unicode Standard §3.9 U+FFFD substitution of maximal subparts"
    status := .proven, prop := ``Utf8DecodeStd, thm := some ``utf8DecodeStd_proven
    notes := "Smoke-tested on 3.15.2: 60k random inputs times both final values, each of strict, ignore, replace, surrogateescape, backslashreplace and surrogatepass against this recursion over the whole input." }
]

end PyLean.UnicodeObj
