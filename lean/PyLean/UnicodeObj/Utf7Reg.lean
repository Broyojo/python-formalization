import PyLean.Registry
import PyLean.UnicodeObj.CodecUtf7EncThm

/-! Registry entries for the 3.15.2 UTF-7 codec against RFC 2152 (CodecUtf7Spec.lean,
CodecUtf7Dec.lean, CodecUtf7Thm.lean, CodecUtf7EncThm.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def utf7Entries : List Entry := [
  { id := "unicodeobj-codec-utf7-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF7Stateful", "PyUnicode_DecodeUTF7"]
    statement := "For every byte string, final flag and error handler (standard, missing, or a user function that raises, returns junk, returns any position, behind the error included, or replaces exc.object), the UTF-7 decoder from any position reads what RFC 2152 reads (u7Spec): direct bytes, '+-' as '+', shift sequences whose base64 bits cut into UTF-16 code units, high+low surrogates joined and lone ones kept, '-' absorbed and other terminators kept; with no error it returns that text and the bytes consumed (final=False and a shift open at the end: the text before its '+', and its position); otherwise it calls the handler once with the text before the error written and CPython's span and reason ('+' and a non-base64 byte: 'ill-formed sequence'; a byte above 127: 'unexpected special character'; six or more bits left at a terminator: 'partial character in shift sequence', from '+' to after the terminator; non-zero padding: 'non-zero padding bits in shift sequence'; final and the input ends in a shift with bits or a high surrogate pending: 'unterminated shift sequence'), the handler's exception is the result, and it goes on from the position it returns in the object it leaves, with its replacement written. PyUnicode_DecodeUTF7 is the text with final."
    source := "RFC 2152 Rules 1-3 and the decoding rule of Rule 2; The Unicode Standard D91; codecs docs: stateful decoding, error handlers; unicodeobject.c:4610-4819"
    status := .proven, prop := ``Utf7DecodeExact, thm := some ``utf7DecodeExact_proven
    notes := "Smoke-tested on 3.15.2 before proving: 300k random inputs (three seeds) times final, a recording handler's first (start, end, reason) and the text before the error against a Python transcription of u7Spec. CPython's choices kept in the spec: a high surrogate pending when a shift ends is written only if the terminator is ASCII (DECODE_DIRECT, :4712-4715), so '+2AA\\xff' under ignore drops U+D800 silently; and bits left at the end of a shift that are six or more but zero are an error, where RFC 2152 Rule 2 only rejects non-zero discarded bits. An 'unterminated shift sequence' is reported with end = the original size (endinpos = size, :4779) even after a handler replaced exc.object with one of another length, so its end can be below its start; the difftest found this and the model carries size. Difftest slice utf87 (u7_decode): handlers by name and scripts that rewind, move anywhere, return negative positions, replace the object, raise." },
  { id := "unicodeobj-codec-utf7-decode-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF7Stateful"]
    statement := "With errors='strict' the UTF-7 decoder raises UnicodeDecodeError('utf7', b, start, end, reason) for exactly the first error of the RFC 2152 reading, and otherwise returns its text and the bytes consumed."
    source := "codecs docs: strict; RFC 2152"
    status := .proven, prop := ``Utf7DecodeStrict, thm := some ``utf7DecodeStrict_proven },
  { id := "unicodeobj-codec-utf7-decode-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF7Stateful"]
    statement := "At every error of the UTF-7 decoder: strict raises the UnicodeDecodeError; ignore goes on after the span, replace writes one U+FFFD, backslashreplace writes \\xhh per byte of the span, all from the end of the span; surrogateescape writes U+DC00+x for the one byte of an 'unexpected special character' and goes on after it, and raises the error for every other reason (those spans start with '+'); surrogatepass raises it; xmlcharrefreplace and namereplace raise TypeError. Every error span is one byte above 127 or starts at '+'."
    source := "codecs docs: error handlers; PEP 383"
    status := .proven, prop := ``Utf7DecodeStd, thm := some ``utf7DecodeStd_proven },
  { id := "unicodeobj-codec-utf7-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF7"]
    statement := "For every str (any code points, lone surrogates included; errors is never read), _PyUnicode_EncodeUTF7 returns RFC 2152 as u7EncSpec writes it: Set D, Set O and space, tab, CR, LF as themselves, '+' as '+-', each maximal run of other characters as '+' then the base64 of its UTF-16 code units padded with zero bits, then '-' if the next character is base64 or '-' or the string ends; b'' for the empty string and MemoryError above PY_SSIZE_T_MAX / 8 characters."
    source := "RFC 2152 Rules 1-3, Set D and Set O; The Unicode Standard D91; unicodeobject.c:4823-4910"
    status := .proven, prop := ``Utf7EncodeExact, thm := some ``utf7EncodeExact_proven
    notes := "Smoke-tested on 3.15.2: 150k random strings over the direct, special, non-BMP and surrogate boundaries. Difftest slice utf87 (u7_encode)." },
  { id := "unicodeobj-codec-utf7-encode-fits", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF7"]
    statement := "For every str, _PyUnicode_EncodeUTF7 writes at most 8 * len bytes, the size of the PyBytesWriter it allocates; its loop writes through out++ with no check of its own, so this is what keeps it in bounds."
    source := "No-crash invariant: PyBytesWriter_Create(len * 8), unicodeobject.c:4837, and the unchecked *out++ of :4846-4908"
    status := .proven, prop := ``Utf7EncodeFits, thm := some ``utf7EncodeFits_proven }
]

end PyLean.UnicodeObj
