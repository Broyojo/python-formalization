# rev35P: plain, multibyte and other codecs, punycode, idna, code.py (114 rows: 111 FAITHFUL, 3 HOLLOW)

## HOLLOW: punycode.py:188 punycode_decode, :220 Codec.decode, :231 IncrementalDecoder.decode (punycode-decode)
Input: m = mmap.mmap(-1, 9); m.write(b"bcher-kva"); codecs.lookup("punycode").decode(m).
3.15.2: AttributeError "'mmap.mmap' object has no attribute 'upper'". Law and English: ('bücher', 9).
mmap.rfind(sub) without a start begins at self->pos (Modules/mmapmodule.c:601), and write(), read() and seek() move it.
After m.seek(0) the answer is ('bücher', 9); after m.seek(6), behind the '-', it is the AttributeError again.
The difftest fills the map with m[:] = b, which leaves the position at 0, so it cannot see this.
The mend for mmap is new in this entry and holds for all three functions, so all three are marked.
Mend: give In.mmap the position, and take the last '-' at or behind it (AttributeError when there is none); generator: seek().
The smaller mend is a sentence that the position of the map is 0. That leaves out a map that was filled by write().
punycode-encode, idna-codec-encode and idna-codec-decode do not depend on the position (iteration, len(), bytes()).

## The questions of the task
- hex, base64, quopri "state calls, not coding": enough here. The callee is fixed by name, with its arguments, the order and
  the length; a law with another callee fails. chcFrame says it. Same form as the accepted zlib_codec.py and bz2_codec.py.
- Plain files: the laws go through to the models of UnicodeObj, so another codec fails (plDecode_wrong3, plEncode_wrong4).
- Multibyte: in all 24 files getcodec() is asked for the same name as CodecInfo(name=...) has (my script).
  This is module code, in no law; chmShared says it in a sentence.
- encode = codecs.x_encode, _buffer_decode = codecs.utf_8_decode, StreamConverter: class attributes, no rows, rightly so.
- normalize_encoding: for names that are not ASCII the entry claims only the answer of the callee.
- code.py:132 and idna.py:232 are mended. Of the six rows that were open again, punycode_decode and
  IncrementalDecoder.decode of punycode got the false sentence on mmap; the other four are no worse.

## Notes (no verdict changed)
- punFrame: "for the decoder nothing else that a buffer object of Python can be" is hard to read; say what is outside.
- final of the incremental methods of charmap, hex, base64, quopri, uu: the mirror has no such argument, so "final is not looked
  at" is only difftested (True, or an object whose truth raises, is passed in the uu test). For undefined it is the third argument.
- hex and the like: that len() of an array or memoryview of wide items counts items follows, but is not said.
  3.15.2: hex of memoryview(array('H', [1, 2])) is (b'01000200', 2); base64 refuses it with a TypeError.
- rot_13: that the answer for an instance of a subclass of str is an exact str is not said.
- Citations of punycode.py and code.py name ranges that hold the rows; all others begin at the row.

## CPython
No bug claimed. That punycode decoding of an mmap depends on its position is an oddity of a kind of input nobody uses there.
Main was not looked at.

## Not checked
No build, audit or difftest. UnicodeObj codecs, Binascii (uuGroups, uuDecoded), the step laws (ReadP, MethK, LenZ, Compared)
and the proofs were taken as given. python -O was not run; the frames name it. The unchanged parts of the laws of punycode
and idna were not derived again.
One slip of mine: a stray command made an empty file /tmp/null.x on this Mac, which the brief forbids; I removed it at once.
