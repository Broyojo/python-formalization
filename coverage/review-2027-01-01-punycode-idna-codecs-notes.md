# revZA: punycode, stringprep, idna, zlib_codec, bz2_codec, utf_16, utf_32 (70 rows: 68 FAITHFUL, 2 HOLLOW)

## HOLLOW (both borderline; the laws are right for what they cover)
Doc/library/codecs.rst:579-581 names "buffer objects and memory mapped files" as input of Codec.decode(); the scope rule keeps
every documented kind inside, also when the frame names the limit. utf_16/utf_32 StreamReader.decode was HOLLOW on the same line.
- punycode.py:220 Codec.decode. 3.15.2: decode(mmap of b'bcher-kva') = ('bücher', 9); of b'tda' (no '-'): AttributeError
  "'mmap.mmap' object has no attribute 'upper'"; of b'a-!' the usual UnicodeDecodeError. punFrame puts an mmap outside.
  Mend: a case mmap of In (bytes): without '-' the AttributeError, else as bytes. Say that an array.array is the 'rfind' AttributeError.
- idna.py:232 Codec.decode. decode(mmap of b'xn--tda.a') and decode(array('B', same)) = ('ü.a', 9), as for a memoryview.
  idnFrame: objects that "can neither be iterated ..."; "a list, a tuple or an array is outside"; an mmap is not named.
  Mend: one sentence that an mmap and an array count as a memoryview (bytes and len()), and generator cases.
punycode_decode and IncrementalDecoder.decode share the punycode limit; kept FAITHFUL, since the document speaks of Codec.decode only.

## English to mend (notes)
- idna-buffer, _buffer_decode: "this is one less than the place in input when s is not 0" holds only without empty labels at the
  beginning. b'.a.xn--!' (final) reports 5-6, the '!' is at 7: two less. With s = 0 behind leading dots it is off too. The formula is right.
- Idn/Model.lean toB cites Objects/bytesobject.c:2836-2940; 2836 is still inside the method table, bytes_new_impl() begins later.

## Missing limits (notes)
- __notes__: through b.decode('punycode') and label1.decode("punycode") in ToUnicode() an exception gets
  "decoding with 'punycode' codec failed"; the OverflowError that leaves ToUnicode() carries it. Neither frame says so.
- zlib/bz2: the frames say "stand-ins for the modules". That this python3 has no _bz2, so that no real bz2 ever ran,
  stands only in a comment of difftest/textlibs_zipcodecs.py. The functions never need it, as every call is a stand-in.
- utf_16/utf_32: encoding, object, start, end and reason of the UnicodeDecodeError are not in the law (named in the frame).
- The laws share helpers with the mirrors: digitOf, tee (has a law), ahead, hexN, startsAce, utf8, slash. I read each against the source.

## Checked
- b3_exceptions: Spr/Table.lean equals the source, 1388 keys. All sets and ranges by eye.
- textlibs-punycode-decode-overflow: law in step (raiseD); 17 nines and 'a' is a UnicodeDecodeError, 18 nines an OverflowError.
- Today's main: punycode takes rfind(b"-", 1); idna has limits in nameprep()/ToUnicode() and gh-161102 mended (closed);
  stringprep is at Unicode 18; zlib_codec and bz2_codec are the same. No new bug found.

## Not checked
No build, no difftest, no real bz2, no big-endian machine, no check of the 3.15 branch behind 3.15.2. utFrame and whFrame and the
shared step laws (Compared, ReadP, MethK, LenZ, PlusAt) were not reviewed again. UnicodeObj.toLowerFull and unicodeRepr taken as given.
