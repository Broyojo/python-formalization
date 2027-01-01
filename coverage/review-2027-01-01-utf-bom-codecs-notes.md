# revXC: encodings/utf_8_sig.py, utf_16.py, utf_32.py (51 rows: 49 FAITHFUL, 2 HOLLOW)

## HOLLOW
- utf_16.py:133 and utf_32.py:128 StreamReader.decode.
  Input: `codecs.getreader('utf-16')(io.BytesIO()).decode(memoryview(b'abcdefgh'))`, also an mmap; for utf-32 `memoryview('ab'.encode('utf-32-le'))`.
  3.15.2 (run for both codecs and both kinds):
  UnicodeDecodeError "'utf-16' codec can't decode bytes in position 0-1: Stream does not start with BOM".
  Law: bomFail (Bom/Model.lean:197) raises TypeError "a bytes-like object is required, not 'memoryview'" for every object.
  Doc/library/codecs.rst:579-581 names "buffer objects and memory mapped files" as input of Codec.decode(), and StreamReader
  is a subclass of Codec. The frame names the limit ("which is no buffer where a UnicodeDecodeError is made of it"), but the
  scope rule keeps every documented kind inside.
  Mend: say of an object whether it is a buffer (as Kinds.buf of Ut/Kinds.lean with rawOf of Sl/Text.lean does) next to its type
  name in bomFail, and give the UnicodeDecodeError then; add a real memoryview to `data` of the difftest. This is borderline:
  StreamReader.read() itself only hands on bytes.

## Same law, kept FAITHFUL
- _buffer_decode of utf_16/utf_32 has the same limit, but it is an internal hook: BufferedIncrementalDecoder.decode()
  calls it with self.buffer + input, which is bytes also for a memoryview. The mend above repairs it too.

## Missing limits or sentences (notes only)
- The fields encoding, object, start, end, reason of the UnicodeDecodeError are not in the law (named in the frame). start and end
  show in the text; `object` does not, so an exception with another object passes.
- That sys.byteorder == 'big' ran only with a stand-in is said only as "stand-ins ... for sys".
- The frame says an object is asked for its length, slices and ==; B.startswith(object) is asked too (bomStarts).
- StreamWriter.encode of utf_8_sig: after a first encode that raises, self.encode is already set, so the mark never comes. The law
  has this order; one sentence would help. IncrementalEncoder has such a sentence.

## Known upstream
- gh-160309 is open. Its title is about StreamReader.read() dropping an incomplete character. The laws say what 3.15.2 does: a begin
  of a mark gives ('', 0), also with final true. decode() of the file (stateless) raises "unexpected end of data" from utf_8_decode.
- Today's main differs in the three files only by _expat_decoding_table in getregentry(). No new bug found.

## Not checked
- No build, no difftest, no big-endian machine. Helper lemmas were read only as far as these laws use them.
