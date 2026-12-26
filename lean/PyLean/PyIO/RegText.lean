import PyLean.Registry
import PyLean.PyIO.ArgTwins
import PyLean.PyIO.NewlineProps
import PyLean.PyIO.TextTellStale
import PyLean.PyIO.InitRead
import PyLean.PyIO.TellNext
import PyLean.PyIO.SeekStart
import PyLean.PyIO.Cookie

/-! Registry entries for the argument and check-order differences of the BytesIO and
StringIO twins (`PyIO/ArgTwins.lean`), and for TextIOWrapper, IncrementalNewlineDecoder,
TextIOBase. -/

namespace PyLean.PyIO

open PyLean.Registry

def textEntries : List Entry := [
  { id := "pyio-bytesio-index-arg-spec", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.read", "BytesIO.seek", "IOBase.readline", "BytesIO.read1"]
    statement := "read(a), readline(a) and seek(a, whence) of an object a that is not None or an int, on every BytesIO state. C converts first: an object without __index__ is refused by type name (TypeError(\"argument should be integer or None, not 'T'\") for read and readline, TypeError(\"'T' object cannot be interpreted as an integer\") for seek) with the stream unchanged; otherwise __index__ runs in every state and the method then runs, closed check included, on the state it left. _pyio checks closed first: a closed stream gives ValueError('read from closed file') or ValueError('seek on closed file') without calling __index__; an open one refuses an object without __index__ with TypeError(f\"{a!r} is not an integer\") (readline too), propagates an exception of __index__ after its actions, and runs the body with no second look at closed, so after an __index__ that closed the stream read(v) returns b'' and seek(v) (v >= 0) sets and returns v."
    source := "the bodies _pyio.py:513-553, :927-948, :975-996 and Python/modsupport.c:15-35, clinic/bytesio.c.h:239, :318, :471-482, bytesio.c:509-525, :561-571, :774-815"
    status := .proven, prop := ``BytesIOIndexArgSpec, thm := some ``bytesIOIndexArgSpec_proven
    notes := "The __index__ actions are the Hook type (close, getbuffer, tell, seek, write), each with its exceptions swallowed, in any order. read1 is read (_pyio.py:950-953). Smoke-tested on 3.15.2: read(x) with x.__index__ closing f gives b'' in _pyio and ValueError in C; seek gives 2 and ValueError; readline gives ValueError('read from closed file') and ValueError('I/O operation on closed file.')." },
  { id := "pyio-bytesio-read-index-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.read", "_io_BytesIO_read_impl"]
    statement := "io.BytesIO.read and _pyio.BytesIO.read agree on the value or the exception class for every state and every argument object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``BytesIOReadIndexTwins, thm := some ``bytesIOReadIndexTwins_refuted
    bug := some "pyio-bytesio-twin-argument-handling"
    notes := "f = BytesIO(b'abc'); f.read(x) where x.__index__ closes f and returns 1: C ValueError (the clinic converter runs __index__ before CHECK_CLOSED, bytesio.c:514), _pyio b'' (closed checked at _pyio.py:928, __index__ called at :938, no re-check)." },
  { id := "pyio-bytesio-seek-index-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.seek", "_io_BytesIO_seek_impl"]
    statement := "io.BytesIO.seek and _pyio.BytesIO.seek agree on the value or the exception class for every state, argument object and whence."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``BytesIOSeekIndexTwins, thm := some ``bytesIOSeekIndexTwins_refuted
    bug := some "pyio-bytesio-twin-argument-handling"
    notes := "f.seek(x) where x.__index__ closes f and returns 2: C ValueError, _pyio sets _pos on the closed stream and returns 2 (_pyio.py:976-987)." },
  { id := "pyio-bytesio-readlines-float-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase.readlines", "_io_BytesIO_readlines_impl"]
    statement := "io.BytesIO.readlines and _pyio.BytesIO.readlines agree on the value or the exception class for every open stream and every float hint."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``BytesIOReadlinesFloatTwins, thm := some ``bytesIOReadlinesFloatTwins_refuted
    bug := some "pyio-bytesio-twin-argument-handling"
    notes := "BytesIO(b'a\\nb\\n').readlines(0.5): C TypeError(\"integer argument expected, got 'float'\") (bytesio.c:605-608), _pyio [b'a\\n'] (0.5 <= 0 is False at _pyio.py:572, then n >= 0.5 at :579). The float comparisons are float_richcompare on the exact binary64 model, for every float." },
  { id := "pyio-bytesio-write-obj", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.write"]
    statement := "write(w) of a str or of an object without the buffer interface raises TypeError in both twins on every stream, open or closed, before looking at closed, and changes nothing: C TypeError(\"a bytes-like object is required, not 'T'\"), _pyio TypeError(\"can't write str to binary stream\") for a str and TypeError(\"memoryview: a bytes-like object is required, not 'T'\") otherwise."
    source := "the bodies _pyio.py:955-960 and bytesio.c:236-247, Objects/abstract.c:447-453, Objects/memoryobject.c:821-823"
    status := .proven, prop := ``BytesIOWriteObj, thm := some ``bytesIOWriteObj_proven
    notes := "The buffer path of write is pinned by pyio-bytesio-tell-after-write, -getvalue-zero-fill, -writes-concat and the core twin agreement." },
  { id := "pyio-bytesio-init-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.__init__", "_io_BytesIO___init___impl", "bytesio_new"]
    statement := "Each constructor, from its own body, gives the initial bytes at position 0, open, with no view, and on those starts the twins agree on every value and exception class under the core hypotheses; a second __init__ with an int raises TypeError in both, _pyio (\"can't concat int to bytearray\") before touching the stream, C (\"a bytes-like object is required, not 'int'\") after emptying it."
    source := "the bodies _pyio.py:884-894 and bytesio.c:1054-1073, :1084-1114; invariant: C accelerator vs pure-Python twin"
    status := .proven, prop := ``BytesIOInitTwins, thm := some ``bytesIOInitTwins_proven
    notes := "The difftest constructs with bytes and calls __init__ again with bytes, bytearray or 1 (pyio_base_diff.py reinit, reinit_obj)." },
  { id := "pyio-bytesio-getstate", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.__getstate__", "bytesio_getstate", "bytesio_getstate_lock_held"]
    statement := "__getstate__ on a closed BytesIO raises ValueError('I/O operation on closed file.') in C and ValueError('__getstate__ on closed file') in _pyio; on an open one it returns the contents and the position ((bytes, pos, None) in C, the instance dict without _lock in _pyio); neither changes the stream."
    source := "the bodies _pyio.py:896-902 and bytesio.c:909-945"
    status := .proven, prop := ``BytesIOGetstate, thm := some ``bytesIOGetstate_proven },
  { id := "pyio-bytesio-getbuffer", pyFile := "Lib/_pyio.py"
    pyFns := ["BytesIO.getbuffer", "_io_BytesIO_getbuffer_impl", "bytesiobuf_getbuffer", "_io_BytesIO_close_impl"]
    statement := "getbuffer() refuses a closed BytesIO (ValueError('getbuffer on closed file') in _pyio, ValueError('I/O operation on closed file.') in C); on an open one it returns a view that leaves contents and position unchanged and, while it lives, makes closing a non-empty stream, truncate(0) of it, and a write past the end raise BufferError, in both twins."
    source := "Doc/library/io.rst (BytesIO.getbuffer: 'As long as the view exists, the BytesIO object cannot be resized or closed'); the bodies _pyio.py:915-920, bytesio.c:386-403"
    status := .proven, prop := ``BytesIOGetbuffer, thm := some ``bytesIOGetbuffer_proven
    notes := "Here the view is an export count; that it reads and writes the live buffer is pyio-bytesio-getbuffer-live (PyIO/BytesShareProps.lean). C close_impl is CHECK_EXPORTS then Py_CLEAR (bytesio.c:886-892): the close clause pins the refusal under a view, and the core simulation the close without one. Releasing it is pyio-bytesio-release-exports." },
  { id := "pyio-stringio-write-refusals", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.write", "_io_StringIO_write_impl"]
    statement := "The refusals of StringIO.write on every stream that __init__ has set up (before that the C write refuses everything: pyio-stringio-object-calls): C raises TypeError(\"string argument expected, got 'T'\") for a non-str whether or not the stream is closed, and ValueError('I/O operation on closed file') for a str on a closed stream; _pyio raises ValueError('write to closed file') for every argument on a closed stream and TypeError(\"can't write T to text stream\") for a non-str on an open one. No refusal changes the stream."
    source := "the bodies _pyio.py:2280-2286 and stringio.c:561-579"
    status := .proven, prop := ``StringIOWriteRefusals, thm := some ``stringIOWriteRefusals_proven },
  { id := "pyio-stringio-write-check-order-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.write", "_io_StringIO_write_impl"]
    statement := "io.StringIO.write and _pyio.StringIO.write raise exceptions of the same class for a non-str argument whenever both streams are open or both are closed."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``StringIOWriteCheckOrderTwins, thm := some ``stringIOWriteCheckOrderTwins_refuted
    bug := some "pyio-bytesio-twin-argument-handling"
    notes := "s.close(); s.write(1): C TypeError (type test at stringio.c:567 before CHECK_CLOSED at :572), _pyio ValueError (closed test at _pyio.py:2282 before the type test at :2284)." },
  { id := "pyio-stringio-newline-check", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._check_newline"]
    statement := "In _pyio.StringIO(value, newline), TextIOWrapper._check_newline runs first: a newline that is not a str or None raises TypeError(\"illegal newline type: <class 'T'>\"), a str outside the five legal values raises ValueError(f\"illegal newline value: {newline!r}\") whatever the initial value, and only a legal newline lets a non-str initial value be refused with TypeError(\"initial_value must be str or None, not T\"); C checks in the same order, refusing the type with TypeError(\"newline must be str or None, not T\"), T cut to 200 bytes (its refusal of the value: pyio-stringio-object-calls)."
    source := "Doc/library/io.rst:1001 (newline can be None, '', '\\n', '\\r' or '\\r\\n'); the bodies _pyio.py:2090-2092, :2122-2126, :2747-2759 and stringio.c:693-721"
    status := .proven, prop := ``PyStringIONewlineCheck, thm := some ``pyStringIONewlineCheck_proven
    notes := "Which newline values succeed is pyio-stringio-py-newline-legal; this entry pins the refusals' classes, messages and order. A repr with non-ASCII characters is compared as '~illegal newline value' by the difftest." },
  { id := "pyio-textio-c-tell-after-next-in-range", pyFile := "Modules/_io/textio.c"
    pyFns := ["_io_TextIOWrapper_tell_impl"]
    statement := "For every byte string, io.TextIOWrapper(io.BytesIO(data), encoding='utf-8') followed by f.seek(f.tell()), next(f), f.flush() and f.tell() returns a position no greater than len(data), or raises."
    source := "invariant: tell() returns a position in the stream (Doc/library/io.rst, TextIOBase.tell: 'Return the current stream position as an opaque number')"
    status := .refuted, prop := ``TextCTellAfterNextInRange, thm := some ``textCTellAfterNextInRange_refuted
    bug := some "pyio-textio-tell-after-next-stale-snapshot"
    notes := "b'\\nb\\xe2\\x82\\xac' (5 bytes): tell() returns 6. next() stops updating the snapshot, flush() re-enables tell(), and tell() asks for skip_bytes = 1 of the empty snapshot (textio.c:2949-2957), decoding the bytes object's terminating NUL. Found by pyio_text_diff seed 44 (coordinator run); the model now reads that NUL (TCm.snapBytes) and calls a longer over-read undefined behaviour." },
  { id := "pyio-stringio-init-read", pyFile := "Lib/_pyio.py"
    pyFns := ["StringIO.__init__", "TextIOWrapper._configure", "TextIOWrapper._get_decoder",
      "TextIOWrapper.newlines", "_io_StringIO___init___impl", "_io_StringIO_newlines_get_impl"]
    statement := "For every legal newline and every str value below the allocation bound, StringIO(value, newline) then newlines, read(), newlines: both twins' read() return the value as the mode stores and reads it (newline=None turns \\r\\n and \\r into \\n, '\\r' and '\\r\\n' turn each \\n into that ending, '' and '\\n' leave it), so the constructor rewinds and the decoder is wrapped with translate exactly for the universal modes; C's newlines is the kinds of the value from construction on (None for the other modes), _pyio's is None until the first read, then the same kinds for the universal modes and AttributeError for the others."
    source := "Doc/library/io.rst:1001-1018 (TextIOWrapper newline), :1118-1120 (StringIO: initial value, stream positioned at the start), :900-904 (newlines); the bodies _pyio.py:2128-2143, :2309-2315, :2597-2619, :2732-2733, :2747-2761 and stringio.c:684-792, :1037-1046"
    status := .proven, prop := ``StringIOInitRead, thm := some ``stringIOInitRead_proven
    notes := "Smoke-tested on 3.15.2: 30000 random values (a, \\n, \\r, é, €, 😀, NUL, a lone surrogate; up to 3000 characters) and every legal newline, both twins: read() and newlines as stated. Scope: StringIO's own TextIOWrapper call (utf-8, surrogatepass, a BytesIO); _configure's BOM branch (:2145-2153) does not run, since the buffer is at 0. _writetranslate = False for newline=None (:2754-2755) is not observable where os.linesep is '\\n'." },
  { id := "pyio-stringio-newlines-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.newlines", "_io_StringIO_newlines_get_impl"]
    statement := "For the universal newline modes, io.StringIO(v, newline).newlines and _pyio.StringIO(v, newline).newlines agree right after construction."
    source := "invariant: C accelerator vs pure-Python twin; Doc/library/io.rst:900-904 ('the newlines translated so far')"
    status := .refuted, prop := ``StringIONewlinesTwins, thm := some ``stringIONewlinesTwins_refuted
    bug := some "pyio-stringio-pyio-newlines-attributeerror"
    notes := "StringIO('a\\n').newlines: C '\\n' (its decoder runs on write, stringio.c:198-200), _pyio None (no decoder before the first read, _pyio.py:2732-2733)." },
  { id := "pyio-stringio-next-flush", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.__next__", "TextIOWrapper.flush"]
    statement := "On every open _pyio.StringIO state, next() is readline() with tell() disabled first: an exception propagates; an empty line raises StopIteration with the snapshot dropped and tell() enabled again; a line is returned, after which tell() raises OSError('telling position disabled by next() call') until flush(), which returns None and re-enables it, so that error can no longer come from tell(). flush() on a closed stream raises ValueError('I/O operation on closed file.') and changes nothing."
    source := "the bodies _pyio.py:2255-2257, :2409-2413, :2629-2636; Doc/library/io.rst (TextIOWrapper: 'tell() ... disabled during iteration')"
    status := .proven, prop := ``StringIONextFlush, thm := some ``stringIONextFlush_proven
    notes := "Smoke-tested on 3.15.2: 20000 random streams, all newline modes, reads before next(); every outcome as stated. Over every state, not only reachable ones; what tell() then returns after next() and flush() is the stale-snapshot case of pyio-textio-c-tell-after-next-in-range (C) and an AssertionError in _pyio." },
  { id := "pyio-stringio-seek-start-end", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper.seek"]
    statement := "On every open _pyio.StringIO state, seek(0) returns 0 and a following read() returns getvalue(); seek(0, 2) returns the buffer's length and a following read() returns ''; seek refuses a closed stream with ValueError('tell on closed file'), a nonzero offset with whence 1 or 2 with UnsupportedOperation, another whence with ValueError('unsupported whence (w)') and a negative cookie with ValueError('negative seek position c'), each changing nothing."
    source := "Doc/library/io.rst (TextIOBase.seek: 'seek(0, SEEK_END)', 'cookie ... previously returned by tell()'); the body _pyio.py:2522-2576"
    status := .proven, prop := ``StringIOSeekStartEnd, thm := some ``stringIOSeekStartEnd_proven
    notes := "Smoke-tested on 3.15.2: 20000 random streams after random reads, writes, next() and seeks, all newline modes. Scope: the cookie 0 and end branches; a cookie that replays chars_to_skip (:2577-2595) is not covered here, so the seek row stays open. seek(0, 2) returns a byte offset in the UTF-8 buffer (bugs/pyio-stringio-pyio-byte-positions.yaml)." },
  { id := "pyio-nldec-chunks", pyFile := "Lib/_pyio.py"
    pyFns := ["IncrementalNewlineDecoder.decode", "IncrementalNewlineDecoder.__init__"]
    statement := "For _pyio.IncrementalNewlineDecoder(None, translate) and every split of a text into chunks, decoded with final=False and then decode('', final=True): the outputs concatenate to the text with \\r\\n and \\r translated to \\n when translate is set, and to the text itself otherwise; the recorded newline kinds are exactly those of the whole text, so a \\r\\n cut between two chunks counts as \\r\\n and never as \\r and \\n; nothing is left pending."
    source := "Lib/_pyio.py:1973-1977 (class docstring: 'translating \\r\\n and \\r into \\n ... ensures that the newline sequence is returned in one piece'); the body :1986-2015"
    status := .proven, prop := ``NDecodeChunks, thm := some ``nDecodeChunks_proven
    notes := "Smoke-tested on 3.15.2: 20000 random chunkings per twin (io and _pyio), alphabet a, b, \\r, \\n, both translate settings: concatenation, newlines and the pending flag as stated. The wrapped UTF-8 decoder is compared by the nldec difftest; this statement is about decoder None." },
  { id := "pyio-nldec-state", pyFile := "Lib/_pyio.py"
    pyFns := ["IncrementalNewlineDecoder.getstate", "IncrementalNewlineDecoder.setstate",
      "IncrementalNewlineDecoder.reset"]
    statement := "setstate(getstate()) of an IncrementalNewlineDecoder, restored into any decoder of the same kind and translate, makes every later decode return what the original would (the state is the wrapped decoder's buffer and pendingcr as the low bit of the flag); reset() makes the decoder a fresh one, with nothing pending, an empty buffer and newlines None."
    source := "the bodies _pyio.py:2017-2038; invariant: getstate/setstate round trip (codecs.IncrementalDecoder.getstate: 'Return the current state of the decoder')"
    status := .proven, prop := ``NDecState, thm := some ``nDecState_proven
    notes := "Smoke-tested on 3.15.2: 20000 random decoders per twin, setstate into a second decoder that had decoded other text, then the same decode; reset gives newlines None and getstate (b'', 0)." },
  { id := "pyio-textio-cookie-layout", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._pack_cookie"]
    statement := "TextIOWrapper._pack_cookie, over Python's unbounded two's-complement | and <<, for every int field (negative and 64 bits or wider included): bit i of the cookie is set exactly when bit i of position, bit i-64 of dec_flags, bit i-128 of bytes_to_feed or bit i-192 of chars_to_skip is set (i past each shift), or i == 256 and need_eof is true; with every field in [0, 2**64) the cookie is position + 2**64*dec_flags + 2**128*bytes_to_feed + 2**192*chars_to_skip + 2**256*bool(need_eof)."
    source := "the body _pyio.py:2392-2400 and its comment (the meaning of a tell() cookie: seek to position, set the decoder flags, feed bytes_to_feed bytes, skip chars_to_skip)"
    status := .proven, prop := ``CookiePack, thm := some ``cookiePack_proven
    notes := "Bit i is (x >> i) & 1, i.e. x // 2**i % 2 (pyBit). Overlapping fields are or-ed: _pack_cookie(2**64, 1) == 2**64, where + would give 2**65. Smoke-tested on 3.15.2 for negative and wide fields; difftest pyio_misc_diff.py (3 seeds, 100%). C cookies use a different byte layout (textio.c:2462-2542), so the twins' numbers differ by design." },
  { id := "pyio-textio-cookie-roundtrip", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._unpack_cookie", "TextIOWrapper._pack_cookie"]
    statement := "_unpack_cookie(_pack_cookie(p, d, b, e, c)) == (p, d, b, bool(e), c) for every field in [0, 2**64); and _pack_cookie(*_unpack_cookie(x)) == x for every int x in [0, 2**257), exactly the ints whose need_eof part is 0 or 1."
    source := "invariant: round trip of the tell()/seek() cookie (Doc/library/io.rst TextIOBase.seek: 'an opaque number returned by tell()'); the bodies _pyio.py:2392-2407"
    status := .proven, prop := ``CookieRoundTrip, thm := some ``cookieRoundTrip_proven
    notes := "With CookieUnpackPack (proven, same theorem file) for the other direction; unpack's divmod is floor division (Lean's Int / and % for a positive divisor). Smoke-tested on 3.15.2: _unpack_cookie(-1) gives four 2**64-1 fields and True." },
  { id := "pyio-textio-cookie-unpack-pack", pyFile := "Lib/_pyio.py"
    pyFns := ["TextIOWrapper._unpack_cookie"]
    statement := "For every int x, _unpack_cookie(x) == (x % 2**64, x // 2**64 % 2**64, x // 2**128 % 2**64, bool(x // 2**256), x // 2**192 % 2**64); and _pack_cookie(*_unpack_cookie(x)) == x exactly when 0 <= x < 2**257."
    source := "invariant: round trip of the tell()/seek() cookie; the bodies _pyio.py:2392-2407"
    status := .proven, prop := ``CookieUnpackAll, thm := some ``cookieUnpackAll_proven
    notes := "need_eof is true for any nonzero rest: _unpack_cookie(2**258) has need_eof True and packs to 2**256. Negative ints never reach it from seek(), which refuses them first (:2560-2561), but _unpack_cookie itself takes any int (_unpack_cookie(-1) gives four 2**64-1 fields and True). Smoke-tested on 3.15.2; difftest pyio_misc_diff.py (3 seeds, 100%)." },
  { id := "pyio-nldec-newlines", pyFile := "Lib/_pyio.py"
    pyFns := ["IncrementalNewlineDecoder.newlines"]
    statement := "IncrementalNewlineDecoder.newlines, the 8-tuple indexed by seennl (LF 1, CR 2, CRLF 4), names exactly the newline kinds seen, in the order '\\r', '\\n', '\\r\\n': None for none, the str for one, a tuple for several; after decoding any text in any chunks it is that for the kinds of the whole text. C's table (newlinesVal) is the same."
    source := "Doc/library/io.rst (TextIOBase.newlines: 'A string, a tuple of strings, or None, indicating the newlines translated so far'); the body _pyio.py:2044-2054"
    status := .proven, prop := ``NDecNewlines, thm := some ``nDecNewlines_proven
    notes := "Difftested through the nldec newlines operation of pyio_text_diff.py (C and _pyio). Smoke-tested on 3.15.2: '\\n\\r' gives ('\\r', '\\n'), '\\r\\r\\n' gives ('\\r', '\\r\\n')." }
]

end PyLean.PyIO
