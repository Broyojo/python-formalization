import PyLean.Registry
import PyLean.PyIO.StringStateProps

/-! Registry entries for `io.StringIO`'s accumulating and realized representations
(`PyIO/StringState.lean`, `PyIO/StringStateSim.lean`, `PyIO/StringStateProps.lean`). -/

namespace PyLean.PyIO

open PyLean.Registry

def stringStateEntries : List Entry := [
  { id := "pyio-stringio-state-invisible", pyFile := "Modules/_io/stringio.c"
    pyFns := ["stringio_new", "_io_StringIO___init___impl", "make_intermediate", "realize",
      "resize_buffer", "write_str", "_io_StringIO_write_impl", "_io_StringIO_getvalue_impl",
      "_io_StringIO_read_impl", "_stringio_readline", "_io_StringIO_readline_impl", "stringio_iternext",
      "_io_StringIO_truncate_impl", "_io_StringIO_seek_impl", "_io_StringIO_tell_impl",
      "_io_StringIO_close_impl", "_io_StringIO_closed_get_impl", "_io_StringIO_line_buffering_get_impl",
      "_io_StringIO_newlines_get_impl"]
    statement := "For io.StringIO and every subclass, an object made by cls.__new__(cls) and then any sequence of __init__(value, newline), read, readline, write, seek, tell, truncate, getvalue, close, __next__, closed, line_buffering and newlines returns exactly what a plain list of code points with a position returns (same values, same exception class and message, including 'I/O operation on uninitialized object' before __init__ and close() returning None on an uninitialized object), with readline's size any object (None, an int, an object with no __index__, or one whose __index__ first initializes, reads, writes, seeks or closes the same stream and then returns an int, raises or returns a non-int: converted, side effects included, before the initialized and closed checks), whether the C object is accumulating in its PyUnicodeWriter or realized in its UCS4 buffer, whatever its capacity, when no allocation fails."
    source := "invariant: the two states are an internal representation (stringio.c:27-32 comment); the bodies stringio.c:133-152, :155-185, :399-407 with its argument conversion clinic/stringio.c.h:115-136 and Python/modsupport.c:15-35, stringio.c:594-607, :651-670, :1008-1013, :1022-1028 and the methods they serve"
    status := .proven, prop := ``SX.StateInvisible, thm := some ``SX.stateInvisible_proven
    notes := "Model PyIO/StringState.lean (SX): mode zero/accum/realized, the writer's text, the buffer as cells (Nat -> Option Nat, unwritten = none, read of none = UndefinedBehavior), capacity with resize_buffer's double comparison (rne53), the ok flag, and an allocation oracle; spec SL is a list and a position. Proof: a per-step simulation (StringStateSim.lean, step_sim) by cases on the operation. Wrong functions rejected by the statement (each gives a different result on some sequence): make_intermediate leaving STATE_REALIZED without filling the buffer, or returning the text without re-adding it to the new writer (the second getvalue differs); realize not copying, or copying one cell short (the following read differs); readline ignoring size, or skipping CHECK_CLOSED; readline checking CHECK_INITIALIZED or CHECK_CLOSED before converting size (a closed stream and readline(2.5) is the converter's TypeError; an __index__ that calls __init__ on a __new__ object reads the new line), swallowing or undoing __index__'s ValueError, a TypeError message other than \"argument should be integer or None, not 'float'\" / \"Idx.__index__() must return an int, not str\", clamping an __index__ result of 2**63 instead of OverflowError \"cannot fit 'Idx' into an index-sized integer\", or reading the text as it was before __index__ wrote to or closed the stream (each run on 3.15.2; SX.readline_size_witnesses); close checking CHECK_INITIALIZED (CPython returns None on a __new__ object), or not setting closed; stringio_new starting with ok set or closed set; the closed getter returning False on an uninitialized object (CPython raises ValueError); line_buffering returning False on a closed stream (that is _pyio's behaviour; C raises ValueError('I/O operation on closed file')). Difftest difftest/pyio_sstate_diff.py (mod sstate_c, CPython 3.15.2, __new__ then edge-heavy operations, subclasses included): 17000/17000 on seeds 6, 7, 8, with readline arguments None, ints, float/str/list/bytes/complex/plain objects and Idx objects whose __index__ runs up to 3 init/read/write/seek/close actions on the stream and returns an int (overflowing ones included), raises or returns str/float/None. Twin: _pyio.StringIO differs on line_buffering after close (False), on __new__ objects (AttributeError instead of the uninitialized ValueError) and on readline(2**63) (returns the line; C OverflowError); recorded here, not filed. Scope limit: an __index__ returning a strict int subclass (DeprecationWarning) is not modelled. Hypotheses: no allocation fails (the failing case is pyio-stringio-memoryerror-overread), and every step, each __index__ action included, below 2**53 code points (SL.Fits, SL.HookFits; the capacity test compares in double)." },
  { id := "pyio-stringio-memoryerror-overread", pyFile := "Modules/_io/stringio.c"
    pyFns := ["realize", "resize_buffer", "_io_StringIO_readline_impl", "_stringio_readline",
      "_io_StringIO_seek_impl", "_io_StringIO_write_impl", "write_str", "_io_StringIO___init___impl"]
    statement := "For every allocation outcome, after a MemoryError no io.StringIO operation reads buffer memory the stream never wrote: it still holds its text or refuses."
    source := "invariant: no read of uninitialised memory from Python code; realize stringio.c:155-185"
    status := .refuted, prop := ``SX.NoUndefinedRead, thm := some ``SX.noUndefinedRead_refuted
    bug := some "pyio-stringio-realize-memoryerror-overread"
    notes := "Witness (SX.realize_overread, decide +kernel): StringIO(newline='\\n'), write of 10 characters (accumulating), seek(0), readline() whose realize fails in resize_buffer -> MemoryError, then readline() scans 10 unwritten cells. realize sets STATE_REALIZED at :163 before the failing steps. Reproduced on 3.15.2 (SIGSEGV after a MemoryError under RLIMIT_AS); fixed on main and the 3.15 branch by gh-160324 (GH-160325, GH-161041), after 3.15.2." },
  { id := "pyio-stringio-intermediate-overread", pyFile := "Modules/_io/stringio.c"
    pyFns := ["make_intermediate", "_io_StringIO_getvalue_impl", "_io_StringIO_write_impl", "write_str"]
    statement := "For every allocation outcome, after a MemoryError no io.StringIO operation reads buffer memory the stream never wrote: it still holds its text or refuses (here: a getvalue() that raised MemoryError, then getvalue())."
    source := "invariant: no read of uninitialised memory from Python code; make_intermediate stringio.c:133-152"
    status := .refuted, prop := ``SX.NoUndefinedRead, thm := some ``SX.noUndefinedRead_refuted'
    bug := some "pyio-stringio-realize-memoryerror-overread"
    notes := "Witness (SX.intermediate_overread, decide +kernel): two writes (accumulating, 5 characters), getvalue() whose PyUnicodeWriter_WriteStr into the new writer fails (:146-148) -> MemoryError with STATE_REALIZED already set (:137), then getvalue() copies 5 unwritten cells (:295). Reproduced on 3.15.2 with _testcapi.set_nomemory(k, k+1), k = 0..3: the second getvalue() returns 1000 characters of garbage; main returns the text." }
]

end PyLean.PyIO
