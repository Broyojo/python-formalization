import PyLean.Registry
import PyLean.PyIO.IOBaseCloseProps
import PyLean.PyIO.IOBaseCProps
import PyLean.PyIO.IOBasePickle

/-! Registry entries for the C `_IOBase`/`_RawIOBase` bodies of Modules/_io/iobase.c (3.15.2):
the close family over the re-entrant `KObj` model (`IOBaseClose.lean`) and the read/write
helpers over the scripted `UObj` model (`Base.lean`), each against `_pyio`. -/

namespace PyLean.PyIO

open PyLean.Registry

def iobaseEntries : List Entry := [
  { id := "pyio-iobase-flush-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_flush_impl"]
    statement := "IOBase.flush() reads only the private closed flag (never the closed property), changes nothing, and returns None when the flag is unset and raises ValueError('I/O operation on closed file.') when set; _pyio's flush is _checkClosed() over the closed property, and the two agree whenever closed is the base property."
    source := "the bodies iobase.c:172-185 (iobase_is_closed :81-84) and _pyio.py:380-385, :473-478; Doc/library/io.rst IOBase.flush"
    status := .proven, prop := ``IOBaseFlushC, thm := some ``iobaseFlushC_proven
    notes := "Wrong functions rejected on 3.15.2: always None (f=io.IOBase(); f.close(); f.flush() raises ValueError); reading the closed property (bugs/pyio-iobase-closed-property-ignored: C returns None); propagating a raising closed property (difftest iob_c, closedprop raise: flush returns None). Scope: __getattribute__ overrides that fail the flag lookup are not modelled." },
  { id := "pyio-iobase-flush-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_flush_impl"]
    statement := "IOBase.flush() gives the same outcome in C and _pyio on every object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseFlushTwins, thm := some ``iobaseFlushTwins_refuted
    bug := some "pyio-iobase-closed-property-ignored"
    notes := "A closed property answering True on an open object: C None, _pyio ValueError." },
  { id := "pyio-iobase-close-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_close_impl"]
    statement := "IOBase.close(), for every object (flush and close overridable, re-entrant, raising or returning any object; __setattr__ able to fail): with the flag set it returns None and calls nothing; otherwise it calls self.flush() once (which may re-enter close(), flushing again), then sets __IOBase_closed through __setattr__: on success the flag is set whatever flush did and flush's exception propagates, else __setattr__'s exception propagates with flush's as __context__ and the flag stays unset; this is _pyio's IOBase.close step for step whenever the base flush cannot tell the twins apart."
    source := "the bodies iobase.c:270-291 and _pyio.py:390-399; Doc/library/io.rst IOBase.close ('This method has no effect if the file is already closed')"
    status := .proven, prop := ``IOBaseCloseC, thm := some ``iobaseCloseC_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest iob_c): calling flush again when already closed (log has one flush); leaving the flag unset when flush raises (flag true after a raising flush); __setattr__'s exception without flush's as __context__ (ctx field); flush's exception winning over __setattr__'s (exc field)." },
  { id := "pyio-iobase-close-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_close_impl"]
    statement := "IOBase.close() gives the same outcome in C and _pyio on every object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseCloseTwins, thm := some ``iobaseCloseTwins_refuted
    bug := some "pyio-iobase-closed-property-ignored"
    notes := "An open object whose closed property answers True and whose flush is the base one: C None, _pyio ValueError from its flush." },
  { id := "pyio-iobase-exit-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["iobase_exit"]
    statement := "IOBase.__exit__(*args) calls self.close() once and returns exactly what it returned (any object) or propagates its exception; _pyio's __exit__ returns None after the same call, so the two agree exactly when close() raised or returned None."
    source := "the bodies iobase.c:507-511 and _pyio.py:487-489; the with-statement protocol (a true __exit__ result suppresses the body's exception)"
    status := .proven, prop := ``IOBaseExitC, thm := some ``iobaseExitC_proven
    notes := "Wrong functions rejected on 3.15.2: returning None (close() returning 1: __exit__ returns 1, bugs/pyio-iobase-exit-returns-close-result); swallowing close()'s exception (difftest iob_c exit with a raising close); calling close() then flush() (difftest log)." },
  { id := "pyio-iobase-exit-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["iobase_exit"]
    statement := "IOBase.__exit__ returns the same value in C and _pyio, so a with block ends the same way."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseExitTwins, thm := some ``iobaseExitTwins_refuted
    bug := some "pyio-iobase-exit-returns-close-result"
    notes := "close() returning 1: C __exit__ returns 1 and the with statement swallows the body's exception; _pyio propagates it." },
  { id := "pyio-iobase-finalize-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["iobase_finalize"]
    statement := "The C IOBase finalizer, for every object: when closed raises (any exception) or is true it calls nothing and reports nothing; otherwise it sets self._finalizing = True (a refusal is ignored), calls self.close() once and hands its exception to sys.unraisablehook, never to the caller; that close() has the outcome _pyio's IOBase.__del__ gets on the same object whenever the base flush cannot tell the twins apart."
    source := "the bodies iobase.c:295-333 and _pyio.py:401-418; Doc/library/io.rst IOBase.__del__"
    status := .proven, prop := ``IOBaseFinalizeC, thm := some ``iobaseFinalizeC_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest iob_c/life_c del): calling close() when closed raises (log empty); skipping close() when setting _finalizing fails (log has setattr then close); propagating close()'s exception (unraisable entry, op returns None)." },
  { id := "pyio-iobase-lifetime-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_PyIOBase_finalize", "iobase_dealloc", "iobase_finalize"]
    statement := "Over an object's life: the finalizer runs at most once (once marked finalized, _PyIOBase_finalize changes nothing and returns 0); the first run marks the object and, from a destructor, returns -1 exactly when close() kept a new reference to self; iobase_dealloc stops after such a resurrection, keeping the object and its weak references, and otherwise clears the weak references (their callbacks run) after everything the finalizer did and frees the object."
    source := "the bodies iobase.c:335-393 with Objects/object.c:578-631 (PyObject_CallFinalizerFromDealloc)"
    status := .proven, prop := ``IOBaseLifeC, thm := some ``iobaseLifeC_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest life_c): running close() again when a resurrected object is released (one close in the log); clearing weak references on resurrection (no weakrefs entry while kept); clearing them before close() (log order). Scope: no heap/GC model beyond the kept reference; tp_clear-style reference drops excluded by policy." },
  { id := "pyio-iobase-cannot-pickle", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_PyIOBase_cannot_pickle"]
    statement := "__getstate__ of every C FileIO, Buffered* and TextIOWrapper object (and subclass) raises TypeError(\"cannot pickle 'N' instances\") for every class name, where N is the part of tp_name after its last '.', truncated to at most 100 UTF-8 bytes without cutting a character (all of it when it fits); _pyio's __getstate__ raises TypeError too."
    source := "the bodies iobase.c:249-255, typeobject.c _PyType_Name, unicodeobject.c %.100s; _pyio.py:850-851"
    status := .proven, prop := ``IOBP.IOBasePickleC, thm := some ``IOBP.iobasePickleC_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest pickle_c): the full qualified name ('a.b' shows 'b'); cutting bytes inside a multi-byte character ('b'+'é'*60 shows 'b'+49 'é'); no truncation (a 101-letter name shows 100)." },
  { id := "pyio-iobase-readline-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_readline_impl"]
    statement := "IOBase.readline(size), for every object and size: a size outside Py_ssize_t raises OverflowError before any call; a peek() or read() answering anything but bytes raises OSError('peek()/read() should have returned a bytes object, not ...') after that call; a peek()/read() raising InterruptedError is called again; for every object whose read is overridden and whose answers are bytes or other exceptions, result, state and call log equal _pyio's IOBase.readline."
    source := "the bodies iobase.c:569-677 (3.15.2) and _pyio.py:513-553"
    status := .proven, prop := ``IOBaseReadlineC, thm := some ``iobaseReadlineC_proven
    notes := "Wrong functions rejected on 3.15.2: _pyio's truth test (read() answering None: C OSError, bugs/pyio-iobase-twin-result-types); no peek() (difftest base_c log has peek(1)); converting size after calling read (readline(2**63) raises OverflowError with an empty log); not retrying InterruptedError (difftest base_c)." },
  { id := "pyio-iobase-readline-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_readline_impl"]
    statement := "readline() gives the same result in C and _pyio for every object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseReadlineTwins, thm := some ``iobaseReadlineTwins_refuted
    bug := some "pyio-iobase-twin-result-types"
    notes := "read() answering b'a' then None (non-blocking, no data yet): C OSError and b'a' lost, _pyio b'a'." },
  { id := "pyio-iobase-iternext-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["iobase_iternext"]
    statement := "next() on every IOBase object calls readline() once: its exception propagates, non-empty bytes are returned, b'' ends the iteration, and None or an int raise TypeError(\"object of type ... has no len()\"); _pyio's __next__ agrees exactly when the answer is bytes or an exception, and through the base readline whenever readline itself agrees."
    source := "the bodies iobase.c:689-703 and _pyio.py:559-563"
    status := .proven, prop := ``IOBaseIternextC, thm := some ``iobaseIternextC_proven
    notes := "Wrong functions rejected on 3.15.2: StopIteration on None (_pyio; C TypeError, bugs/pyio-iobase-twin-result-types); returning b'' instead of ending (difftest base_c); a truth test on 0 (C TypeError \"object of type 'int' has no len()\")." },
  { id := "pyio-iobase-iternext-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["iobase_iternext"]
    statement := "next() gives the same outcome in C and _pyio for every object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseIternextTwins, thm := some ``iobaseIternextTwins_refuted
    bug := some "pyio-iobase-twin-result-types"
    notes := "readline() answering None: C TypeError, _pyio StopIteration." },
  { id := "pyio-iobase-writelines-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_writelines"]
    statement := "IOBase.writelines(lines), for every object and iterable: _checkClosed first (closed raising AttributeError counts as open, any other exception or a true value stops it before any write); a write() raising InterruptedError is called again with the same line; otherwise result, state and call log equal _pyio's IOBase.writelines (lines written in order up to the first raising write, else the iterator's outcome)."
    source := "the bodies iobase.c:792-828 and _pyio.py:583-591"
    status := .proven, prop := ``IOBaseWritelinesC, thm := some ``iobaseWritelinesC_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest base_c): no closed check (a closed stream raises ValueError with no write); continuing after a raising write (log stops); not retrying InterruptedError (the line is written twice)." },
  { id := "pyio-iobase-rawread-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__RawIOBase_read_impl"]
    statement := "RawIOBase.read(size), for every object and int size: None or a negative size is self.readall(); a size outside Py_ssize_t raises OverflowError, and bytearray(size) refuses sizes above PY_SSIZE_T_MAX - 33 or of 2**47 bytes or more, all with no call; otherwise readinto(b) is called once with len(b) == size and its answer decides: its exception, None, ValueError for a count outside [0, size] or Py_ssize_t, TypeError for bytes, BufferError when a view was kept, else the first k bytes of a buffer that is uninitialised where readinto stored nothing; _pyio raises the same class when C raises, succeeds when C does, and returns the same bytes whenever readinto stored the k bytes it reports."
    source := "the bodies iobase.c:923-961 (3.15.2) and _pyio.py:610-627"
    status := .proven, prop := ``IOBaseRawReadC, thm := some ``iobaseRawReadC_proven
    notes := "Wrong functions rejected on 3.15.2: a zeroed buffer (_pyio; readinto answering 1 without storing: C returns an uninitialised byte, _pyio b'\\x00', covered by bugs/pyio-bufferedreader-uninitialized-read); accepting a count above size (ValueError 'readinto returned 5 outside buffer size 4'); read(-1) calling readinto (log shows read(131072), i.e. readall). Memory limit 2**47 is the pod's allocator bound (stated scope)." },
  { id := "pyio-iobase-readall-c", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__RawIOBase_readall_impl"]
    statement := "RawIOBase.readall() on every object: read(DEFAULT_BUFFER_SIZE) raising InterruptedError is called again; a first answer None is returned; an int or other non-bytes answer raises TypeError('read() should return bytes'); when every answer is bytes, None or another exception, result, state and log equal _pyio's RawIOBase.readall (chunks joined up to the first b''/None, or the first exception)."
    source := "the bodies iobase.c:971-1020 (3.15.2) and _pyio.py:629-638"
    status := .proven, prop := ``IOBaseReadallC, thm := some ``iobaseReadallC_proven
    notes := "Wrong functions rejected on 3.15.2: a truth test (_pyio; read() answering 0: C TypeError); returning b'' for a first None (C None, difftest base_c); not retrying InterruptedError (difftest base_c)." },
  { id := "pyio-iobase-readall-twins", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__RawIOBase_readall_impl"]
    statement := "readall() gives the same outcome in C and _pyio for every object."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``IOBaseReadallTwins, thm := some ``iobaseReadallTwins_refuted
    bug := some "pyio-iobase-twin-result-types"
    notes := "read() answering 0: C TypeError('read() should return bytes'), _pyio returns 0; a bytearray: C TypeError, _pyio joins it." }
]

end PyLean.PyIO
