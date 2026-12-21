import PyLean.Registry
import PyLean.PyIO.BufCRows

/-! Registry entries for the C bodies of `Modules/_io/bufferedio.c` stated over `BC2`
(`PyIO/BufCRows.lean` and its companions). -/

namespace PyLean.PyIO

open PyLean.Registry

/-- The difftest that checks `BC2` against `io` end to end. -/
def bufCDiffNote : String :=
  "Difftest pyio_buffered_diff.py (buf_c against io on 3.15.2, every result, the raw's call log with re-entered outcomes, and its final contents): see the run recorded in the commit that added this entry."

def bufferedCEntries : List Entry := [
  { id := "pyio-buffered-c-raw-pos", pyFile := "Modules/_io/bufferedio.c"
    pyFns := ["_buffered_raw_tell", "_buffered_raw_seek"]
    statement := "_buffered_raw_tell and _buffered_raw_seek, for every state: with an attached raw stream that has no re-entering hooks, exactly one call raw.tell() (or raw.seek(target, whence) with those arguments), and for every answer: an exception propagates unchanged (abs_pos kept); a str raises TypeError(\"'str' object cannot be interpreted as an integer\"); an int outside Py_off_t raises ValueError(\"cannot fit 'int' into an offset-sized integer\"); a negative int raises OSError('Raw stream returned invalid position <n>'); otherwise abs_pos becomes n and n is returned. For every hook and handler, a success is an n with 0 <= n within Py_off_t and abs_pos = n. With self->raw NULL, raw_tell dereferences it (the process dies) and raw_seek raises SystemError('null argument to internal routine') with no change."
    source := "invariant: no internal error leaking, results in range (abs_pos is trusted by RAW_TELL, bufferedio.c:405-406); the bodies bufferedio.c:784-802, :805-835"
    status := .proven, prop := ``RawPosSpec, thm := some ``rawPosSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (scratch smoke test, raw.tell answering -3, 'x', 2**63, 2**63-1 to io.BufferedReader(raw, 4).tell()): accepting a negative position (3.15.2 raises OSError('Raw stream returned invalid position -3')); mapping a str to ValueError (TypeError(\"'str' object cannot be interpreted as an integer\")); clamping or wrapping 2**63 (ValueError(\"cannot fit 'int' into an offset-sized integer\")); refusing 2**63-1 (returned as is); raw.seek answering -1 or 'x' to seek(0) gives the same OSError/TypeError. A raw_tell that set abs_pos before its checks, or never, fails conjuncts 1-4. The NULL raw of raw_seek is PyObject_CallMethodObjArgs's null_error (Objects/call.c); the C callers reach it only after a re-entrant detach. " ++ bufCDiffNote },
  { id := "pyio-buffered-c-tell", pyFile := "Modules/_io/bufferedio.c"
    pyFns := ["_io__Buffered_tell_impl"]
    statement := "tell() of io.BufferedReader/Writer/Random, for every state: uninitialized or detached raises the CHECK_INITIALIZED ValueError ('raw stream has been detached' after detach) with no call; otherwise, with an attached raw that has no hooks and for every answer of raw.tell(), its failure (as in pyio-buffered-c-raw-pos) propagates, and a position p gives max(p - RAW_OFFSET, 0), RAW_OFFSET being raw_pos - pos when a read or write buffer is valid and raw_pos >= 0, else 0, with abs_pos = p and nothing else changed (no lock, no closed check). For every hook and handler, a success is a non-negative int."
    source := "Doc/library/io.rst (IOBase.tell: 'Return the current stream position'); GH-95782 (bufferedio.c:1346-1348); the body :1335-1351"
    status := .proven, prop := ``TellCSpec, thm := some ``tellCSpec_proven
    notes := "Wrong functions rejected on 3.15.2: returning the raw position (io.BufferedReader(raw, 4) after read(1) of b'abcdefgh' reports 1 while raw.tell() is 4); not clamping (raw.tell() forced to 1 after read(1) gives 0, not -2); checking closed first (the raw logs only 'tell', no 'closed'); the uninitialized message after detach (3.15.2 says 'raw stream has been detached'). Twin: _pyio's tell differs in messages (OSError('tell() returned an invalid position'), the TypeError of str < 0) and in what it subtracts; pyio-bufferedrandom-failed-seek-twins records where the positions diverge. " ++ bufCDiffNote },
  { id := "pyio-buffered-c-forward", pyFile := "Modules/_io/bufferedio.c"
    pyFns := ["_io__Buffered_simple_flush_impl", "buffered_closed", "_io__Buffered_closed_get_impl",
      "_io__Buffered_seekable_impl", "_io__Buffered_readable_impl", "_io__Buffered_writable_impl"]
    statement := "BufferedReader.flush() (simple_flush), the closed getter, buffered_closed, seekable(), and a reader's readable() / a writer's writable(), for every state: uninitialized or detached raises the CHECK_INITIALIZED ValueError with no call; otherwise exactly one call on the raw stream (raw.flush(), the raw's closed attribute, raw.seekable()/readable()/writable()) with no closed check, no lock and no other change, and the raw's answer is returned as it is, for every answer: flush()'s value (None or an int, not replaced by None) or the closed raw's exception; an inquiry's bool or int (not converted); closed's value, true or false whatever the raw's state, or its exception (buffered_closed gives the same through PyObject_IsTrue)."
    source := "invariant: C methods forward to the raw stream (bufferedio.c:513-518, :521-532, :541-546, :640-645, :653-658, :666-671)"
    status := .proven, prop := ``ForwardCSpec, thm := some ``forwardCSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (scratch smoke test): a flush that returns None (a raw whose flush returns 42 makes io.BufferedReader.flush() return 42; _pyio returns None); one that checks closed first (io logs only ['flush'], _pyio ['closed', 'flush']); an inquiry converted to bool (readable() returning 7 gives 7); a closed getter that inverts or reads the buffer state (a raw whose closed is 5 gives 5, one call). After detach all raise ValueError('raw stream has been detached'). Scope: the harness raw has these methods and attribute; a raw whose closed is an int is the scripted lie (CStep.lie gives a bool: a truthy int answers as True in buffered_closed, as itself in the getter, so the getter's int case is covered only by the difftest's honest raw). " ++ bufCDiffNote },
  { id := "pyio-buffered-c-reset", pyFile := "Modules/_io/bufferedio.c"
    pyFns := ["_bufferedreader_reset_buf", "_bufferedwriter_reset_buf"]
    statement := "_bufferedreader_reset_buf sets read_end = -1 and nothing else; afterwards the read buffer is invalid, READAHEAD is 0 and RAW_OFFSET counts only a valid write buffer (raw_pos - pos when write_end != -1 and raw_pos >= 0, else 0). _bufferedwriter_reset_buf sets write_pos = 0, write_end = -1 and nothing else; afterwards the write buffer is invalid and RAW_OFFSET counts only a valid read buffer. For every state."
    source := "the macros VALID_READ_BUFFER/VALID_WRITE_BUFFER, READAHEAD, RAW_OFFSET (bufferedio.c:384-403) and the bodies :1578-1581, :1925-1929"
    status := .proven, prop := ``ResetSpec, thm := some ``resetSpec_proven
    notes := "Wrong functions that fail: read_end = 0 (the buffer stays valid, so RAW_OFFSET still subtracts raw_pos - pos: tell after a reset would move), resetting pos as well, write_end = 0. On 3.15.2: after read(1) of b'abcdefgh' at buffer size 4, seek(6) (the slow path, which resets) then read(1) returns b'g' through a new raw readinto and tell() is 7; a reset that left read_end valid would serve the stale b'b'. " ++ bufCDiffNote },
  { id := "pyio-buffered-c-read-fast", pyFile := "Modules/_io/bufferedio.c"
    pyFns := ["_bufferedreader_read_fast"]
    statement := "_bufferedreader_read_fast(n), for every state with the buffer allocated: n <= READAHEAD returns the n bytes at pos and advances pos by n, with no call; otherwise None (the caller then takes the locked slow path) with nothing changed. With the buffer NULL (a re-entered __init__ that failed to allocate) and pos = 0, 0 < n <= READAHEAD gives n uninitialized bytes (PyBytes_FromStringAndSize(NULL, n))."
    source := "the comment bufferedio.c:1779-1780 ('Read n bytes from the buffer if it can, otherwise return None'); the body :1782-1795"
    status := .proven, prop := ``ReadFastSpec, thm := some ``readFastSpec_proven
    notes := "Wrong functions that fail: returning the buffered bytes when fewer than n are there (must be None), advancing pos by READAHEAD, copying from 0 instead of pos. On 3.15.2: read(1) twice on a 4-byte fill gives b'a' then b'b' with one raw readinto; read(5) then makes another raw call. Scope: PyBytes_FromStringAndSize's own MemoryError for n bytes is not modelled (n is at most the allocated buffer_size). " ++ bufCDiffNote }
]

end PyLean.PyIO
