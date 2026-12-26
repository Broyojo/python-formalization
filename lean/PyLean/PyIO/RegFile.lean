import PyLean.Registry
import PyLean.PyIO.BaseProps
import PyLean.PyIO.BaseStubs
import PyLean.PyIO.Cookie
import PyLean.PyIO.RWPair
import PyLean.PyIO.OpenEnd

/-! Registry entries for FileIO, IOBase, RawIOBase, open, text_encoding. -/

namespace PyLean.PyIO

open PyLean.Registry

def fileEntries : List Entry := [
  { id := "pyio-open-end", pyFile := "Lib/_pyio.py"
    pyFns := ["open"]
    statement := "_pyio.open, end to end, for every argument and every scripted os.fspath, warnings.warn, FileIO, _isatty_open_only(), buffered constructor, text_encoding warning, TextIOWrapper, text.mode assignment and close(): fspath's exception propagates; otherwise the first failing argument rule (source order) raises its exception with no FileIO made; a binary mode with buffering 1 calls warnings.warn(\"line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used\", RuntimeWarning, 2) (its exception propagates, no file opened); FileIO(file, raw mode, closefd, opener=opener) is called and its exception propagates unchanged with no close(); then the try-body callbacks run in order (isatty for a negative buffering, the mode's buffered class with its size, for text text_encoding's warnings.warn(\"'encoding' argument not specified.\", EncodingWarning, 3) when encoding is None and warn_default_encoding is set (text_encoding called with its default stacklevel 2), TextIOWrapper, text.mode); every warnings.warn is logged with its message, category and stacklevel, and its outcome may depend on all three; the first that raises (or buffering 0 in text mode, ValueError(\"can't have unbuffered text I/O\")) makes one close(), last, on the object result holds (FileIO until the buffer exists, the buffer until the wrapper exists, then the wrapper) and its exception propagates unless close() raises, whose exception replaces it; otherwise the FileIO (binary, buffering 0), the buffer, or the wrapper is answered with no close()."
    source := "the docstring _pyio.py:78 ('Open file and return a stream. Raise OSError upon failure'), :94-131, :174-187; the body :194-272"
    status := .proven, prop := ``OpenEndSpec, thm := some ``openEndSpec_proven
    notes := "The statement is pyOpen's exact (calls, answer) for every env and argument, with the checks as the rule list openRules, the raw mode as rawModeOf (the letters of 'xrwa+' present) and the try body as a list of callback stages (openStages), each carrying the object result holds while it runs; runStages stops at the first raise. Proven through openCheckSpec (the checks) and openBody_try (the try body equals openTry for every callback outcome: buffering 1 / negative / 0 / above 1, binary or text, encoding None or a str, warn_default_encoding set or not, each callback raising or returning). Smoke-tested on 3.15.2 (_pyio): a missing file raises FileNotFoundError; 'rw' raises the read/write/append ValueError before FileIO; buffering 0 with 'r' raises the unbuffered ValueError; a BufferedReader whose __init__ raises KeyError closes the FileIO once and KeyError propagates; with FileIO.close raising OSError('close') that OSError propagates instead; a TextIOWrapper raising KeyError closes the BufferedReader, not the FileIO. Wrong functions that fail: answering the FileIO when a check fails (the rule's error, no fileio call); turning FileIO's FileNotFoundError into ValueError('x') (rawInit's exception propagates unchanged); closing the FileIO when FileIO itself raised; closing the FileIO when the TextIOWrapper constructor failed (result is then the buffer); letting the first exception win over close()'s; skipping isatty for buffering -1. Warnings (fix of review 69660e21): env.warn is a function of (message, category, stacklevel) and OEv.warn logs all three, so an open that warns with another message, another category, stacklevel 1, or calls text_encoding(encoding, 1) (EncodingWarning stacklevel 2) changes the log and fails. Smoke-tested on 3.15.2 with a warnings.warn spy and with warnings.catch_warnings(record=True) under -X warn_default_encoding: open(p, 'wb', 1) calls warn(<that message>, RuntimeWarning, 2) and open(p, 'r') warn(\"'encoding' argument not specified.\", EncodingWarning, 3); both records name the calling script's file and the line of the open call. Difftest pyio_open_diff.py logs [message, category, stacklevel] for every warn and scripts its outcome per message/category (open_code, EncodingWarning, other): 3.15.2 seeds 1, 2, 3 each 20000/20000 (see pyio-open-cleanup)." },
  { id := "pyio-open-cleanup", pyFile := "Lib/_pyio.py"
    pyFns := ["open"]
    statement := "_pyio.open, for every argument and every scripted FileIO, buffered constructor, TextIOWrapper, close() and warnings.warn: on success no close() is called; on failure either the file was never opened (an argument check failed, the only calls being __fspath__ and warnings.warn, or FileIO itself raised), or FileIO returned and exactly one close() was then called, last, on the newest object made (the TextIOWrapper once its constructor returned, else the buffered object once its constructor returned, else the FileIO), and an exception from that close() replaces the first, which otherwise propagates unchanged."
    source := "the docstring _pyio.py:78 ('Open file and return a stream. Raise OSError upon failure'); the body :194-272 (the try/except of :233-272)"
    status := .proven, prop := ``OpenCleanupSpec, thm := some ``openCleanupSpec_proven
    notes := "The model (pyOpen, PyIO/Open.lean) mirrors every check of :194-232 in order with its message (formatted reprs as ~), the raw mode of :233-239, the isatty/blksize buffer-size rule of :242-249, the class choice of :254-261, text_encoding (the pyio-text-encoding model) and the text.mode assignment. Wrong functions that fail: no close on failure; closing the FileIO when the TextIOWrapper constructor failed (result is then the buffer); letting the first exception win over close()'s; a close on success; closing twice. open keeps no state, so a re-entrant open in a callback is a fresh call. Difftest pyio_open_diff.py swaps FileIO, the buffered classes, TextIOWrapper, warnings.warn and the sys that _pyio reads for recording stand-ins and compares open's answer or exception and every call in order: on 3.15.2 seeds 1, 2, 3 each 20000/20000." },
  { id := "pyio-open-checks", pyFile := "Lib/_pyio.py"
    pyFns := ["open"]
    statement := "_pyio.open's argument checks, for every argument and warnings.warn: the file goes through os.fspath first (its exception propagates); then the first failing rule in source order raises: mode not a str TypeError('invalid mode: ...'), buffering not an int TypeError('invalid buffering: ...'), encoding/errors neither None nor a str TypeError('invalid encoding/errors: ...'), a character outside 'axrwb+t' or a repeated one ValueError('invalid mode: ...'), t and b ValueError(\"can't have text and binary mode at once\"), several of x/r/w/a ValueError(\"can't have read/write/append mode at once\"), none ValueError('must have exactly one of read/write/append mode'), binary with an encoding, errors or newline ValueError(\"binary mode doesn't take an encoding/errors/newline argument\"); otherwise a binary mode with buffering == 1 calls warnings.warn(\"line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used\", RuntimeWarning, 2) once (its exception propagates), and FileIO gets the file fspath gave and the raw mode made of the letters of 'xrwa+' present, in that order."
    source := "the docstring _pyio.py:94-112 (the mode table), :122-124 (buffering 1 in binary mode); Doc/library/functions.rst (open); the messages of :196-232"
    status := .proven, prop := ``OpenCheckSpec, thm := some ``openCheckSpec_proven
    notes := "The rules are stated in the docstring's terms (membership, Nodup, the count of x/r/w/a, rawModeOf as a filter of 'xrwa+'), not the body's set arithmetic and Bool flags; the proof (openCheck_mode) walks the checks in order. The 'invalid file' TypeError of :196-197 is unreachable (fspath answers a str, bytes or int, fspath_shape). Smoke-tested on 3.15.2: open('f', 'rw') raises the read/write/append ValueError, 'tb' text-and-binary first, 'rr' invalid mode, 'b' must-have-one, ('f', 'rb', encoding='x') the encoding one, ('f', 'wb', 1) warns RuntimeWarning; the difftest logs FileIO's raw mode ('br+' gives 'r+', '+a' gives 'a+'). Wrong functions that fail: raising ValueError at once; checking t/b after the x/r/w/a count; building the raw mode in the mode string's order; warning for text mode with buffering 1. Difftest pyio_open_diff.py (see pyio-open-cleanup)." },
  { id := "pyio-open-mode-rules", pyFile := "Lib/_pyio.py"
    pyFns := ["open"]
    statement := "For arguments of the right types (fspath succeeds, a str mode, an int buffering, encoding/errors None or a str) and a warnings.warn that returns, open's checks of :194-232 pass exactly when every mode character is one of 'axrwb+t', none repeats, not both t and b, exactly one of x/r/w/a, and a binary mode has encoding, errors and newline None."
    source := "the docstring _pyio.py:94-112 (the mode table) and Doc/library/functions.rst (open)"
    status := .proven, prop := ``OpenModeSpec, thm := some ``openModeSpec_proven
    notes := "Derived from pyio-open-checks (firstFail_none: no rule fails exactly when every rule's condition is false). Wrong functions that fail: raising ValueError at once (a valid mode must pass); accepting a repeated letter; accepting 'b' with newline=''." },
  { id := "pyio-open-result", pyFile := "Lib/_pyio.py"
    pyFns := ["open"]
    statement := "For every argument that passes the checks, every blksize and _isatty_open_only() answer, with FileIO, the buffered constructor, TextIOWrapper, text.mode, close() and warnings.warn all returning: open makes exactly these calls and answers: __fspath__ (if any), the RuntimeWarning for a binary mode with buffering == 1, FileIO(file, rawmode, closefd, opener=opener) with closefd and opener passed as given, _isatty_open_only() exactly when buffering is negative; buffering 0 answers the FileIO in binary mode and in text mode closes it and raises ValueError(\"can't have unbuffered text I/O\"); otherwise BufferedRandom for '+', else BufferedWriter for x/w/a, else BufferedReader, of size buffering, or max(min(blksize, 8 MiB), DEFAULT_BUFFER_SIZE) for 1 or a negative value, answered in binary mode; in text mode text_encoding (an EncodingWarning when encoding is None and warn_default_encoding is set) then TextIOWrapper(buffer, encoding or utf-8/locale, errors, newline, line_buffering) with errors and newline as given and line buffering exactly when buffering is 1, or negative and _isatty_open_only() answered true, then text.mode is set and the TextIOWrapper answered."
    source := "the docstring _pyio.py:114-131 (buffering, line buffering only in text mode, 0 only in binary mode), :174-187 (opener; the class per mode)"
    status := .proven, prop := ``OpenResultSpec, thm := some ``openResultSpec_proven
    notes := "The complete calls and answer when no callback raises; with pyio-open-cleanup (failures of each callback) and pyio-open-checks (argument errors) this pins open's body. Proven through openBody_char (the try body, by buffering 1 / negative / 0 / above 1) and openCheckSpec. Smoke-tested on 3.15.2 with real files: open(p, 'rb') gives a BufferedReader of 131072 bytes, 'w' with buffering 1 a TextIOWrapper over a BufferedWriter with line buffering, 'br+' a BufferedRandom, '+a' a TextIOWrapper over a BufferedRandom, 'r+' with 7 a buffer of 7, 'wb' with 0 the FileIO, 'w' with 0 the ValueError, 'wb' with 1 a RuntimeWarning and 131072; an opener is called with the path; the difftest's stand-ins check closefd and opener reach FileIO as given. Wrong functions that fail: BufferedReader for every mode; BufferedWriter for 'r+'; size buffering for buffering 1; line buffering for any interactive file whatever buffering; dropping newline or errors before TextIOWrapper; passing closefd=True always. Difftest pyio_open_diff.py logs FileIO's file, raw mode, closefd and opener and TextIOWrapper's encoding, errors, newline and line buffering." },
  { id := "pyio-open-code", pyFile := "Lib/_pyio.py"
    pyFns := ["_open_code_with_warning"]
    statement := "_open_code_with_warning(path), end to end, for every path and every scripted callback: warnings.warn('_pyio.open_code() may not be using hooks', RuntimeWarning, 2) first (logged with that message, category and stacklevel; its scripted outcome may depend on them), whose exception propagates with nothing else called; then os.fspath(path) (its exception propagates); then FileIO(f, 'r', closefd=True, opener=None), whose exception (a missing file's FileNotFoundError) propagates unchanged with no close(); then _isatty_open_only() and BufferedReader(raw, max(min(blksize, 8 MiB), DEFAULT_BUFFER_SIZE)): an exception of either closes the FileIO once and propagates, unless close() raises, whose exception replaces it; otherwise the answer is that BufferedReader (no line buffering, no text layer, whatever isatty answered)."
    source := "the docstring _pyio.py:277-286 ('Opens the provided file with mode rb'); the body :287-290, and open's :194-272"
    status := .proven, prop := ``OpenCodeEndSpec, thm := some ``openCodeEndSpec_proven
    notes := "The model (openCode, PyIO/Open.lean) is the warning then pyOpen with mode 'rb' and the defaults of :75-76; the proof instantiates pyio-open-end (openEndSpec_proven) at those arguments, so every path of open's body is covered with the 'rb' answers. Smoke-tested on 3.15.2 (_pyio): a missing path raises FileNotFoundError; with warnings as errors the RuntimeWarning propagates first, even for a missing path; an existing file gives a BufferedReader; the difftest's stand-ins (fn opencode_py in pyio_open_diff.py, 15% of cases, the warning raising in 20% of them) check every call. Wrong functions that fail: answering a BufferedReader even when FileIO raises (FileIO's exception must propagate); no close() when BufferedReader raises; open without the warning; the warning after open; mode 'r' (a TextIOWrapper); continuing after the warning raised; skipping _isatty_open_only(); warning with another message or with stacklevel 1 (the warn event carries both and env.warn is a function of them; fix of review 69660e21). Smoke-tested on 3.15.2: a warnings.warn spy sees ('_pyio.open_code() may not be using hooks', RuntimeWarning, 2), and catch_warnings(record=True) attributes the warning to the caller's file and line. Difftest: 3.15.2 seeds 1, 2, 3 each 20000/20000 with every warn's message, category and stacklevel compared." },
  { id := "pyio-base-inquiries-false", pyFile := "Modules/_io/iobase.c"
    pyFns := ["_io__IOBase_seekable_impl", "_io__IOBase_readable_impl", "_io__IOBase_writable_impl"]
    statement := "On an IOBase object whose class does not override them, seekable(), readable() and writable() return False and leave the object unchanged (both twins)."
    source := "Doc/library/io.rst (IOBase.readable/seekable/writable); invariant: C and Python twins agree"
    status := .proven, prop := ``BaseInquiriesFalse, thm := some ``baseInquiriesFalse_proven
    notes := "The bodies are constants (Py_RETURN_FALSE, `return False`): the rows of both twins are excluded as trivial in the inventory. What the default answers cause is stated by pyio-base-checks." },
  { id := "pyio-base-checks", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase._checkSeekable", "IOBase._checkReadable", "IOBase._checkWritable",
      "iobase_check_seekable", "iobase_check_readable", "iobase_check_writable",
      "_PyIOBase_check_seekable", "_PyIOBase_check_readable", "_PyIOBase_check_writable"]
    statement := "_checkSeekable, _checkReadable and _checkWritable, over an inquiry that may be overridden to answer any object or raise: each twin calls the object's own inquiry once and propagates its exception; _pyio tests the answer's truth, returns None for a truthy one and raises UnsupportedOperation(msg), or the default 'File or stream is not seekable./readable./writable.' when msg is None; C accepts only the object True and returns it, refuses anything else with the default message, and refuses a msg argument with TypeError('_IOBase._checkSeekable() takes no arguments (1 given)') before asking. With the base inquiries both raise the default message and change nothing."
    source := "the bodies _pyio.py:430-463 and iobase.c:414-494, :845-848; Doc/library/io.rst (IOBase.seekable: 'If False, seek(), tell() and truncate() will raise OSError')"
    status := .proven, prop := ``BaseChecks, thm := some ``baseChecks_proven
    notes := "Smoke-tested on 3.15.2: seekable() True gives True in C and None in _pyio; readable() 1 gives UnsupportedOperation in C and None in _pyio; _checkSeekable('m') gives TypeError in C and UnsupportedOperation('m') in _pyio." },
  { id := "pyio-base-checks-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase._checkSeekable", "_PyIOBase_check_seekable"]
    statement := "For every answer of the object's seekable(), _checkSeekable() returns the same value or raises the same exception class in both twins."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``BaseChecksTwins, thm := some ``baseChecksTwins_refuted
    bug := some "pyio-buffered-init-inquiry-truthy"
    notes := "seekable() returning 1: iobase.c:419 refuses it (`res != Py_True`), _pyio.py:433 accepts it. The same check behind the Buffered* constructors." },
  { id := "pyio-base-unsupported-ops", pyFile := "Lib/_pyio.py"
    pyFns := ["iobase_unsupported", "_io__IOBase_truncate_impl",
      "_io__IOBase_fileno_impl", "IOBase._unsupported", "IOBase.seek", "IOBase.truncate", "IOBase.fileno"]
    statement := "seek(0), truncate() and fileno() on a bare IOBase, and tell() when seek is not overridden, leave the object unchanged and raise UnsupportedOperation with the method name in C ('seek', 'truncate', 'fileno') and with '<class name>.<method>() not supported' in _pyio, for every class name."
    source := "Doc/library/io.rst (IOBase: methods 'raise UnsupportedOperation'); the bodies iobase.c:87-91, :119-125, :153-159, :528-533 and _pyio.py:341-344, :348-376, :495-501"
    status := .proven, prop := ``BaseUnsupportedOps, thm := some ``baseUnsupportedOps_proven
    notes := "seek is stated for valid arguments only: C converts them first (pyio-iobase-seek-c). Smoke-tested on 3.15.2 with a subclass S: 'S.seek() not supported' and so on in _pyio, 'seek' in C." },
  { id := "pyio-base-tell-dispatch", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase.tell", "_io__IOBase_tell_impl"]
    statement := "tell() is self.seek(0, 1) in both twins: with an overriding seek it calls that seek exactly once with (0, 1) and returns what it returned, or raises what it raised; without one it raises the base seek's UnsupportedOperation."
    source := "Doc/library/io.rst (IOBase.tell: 'Return the current stream position'); the bodies _pyio.py:366-368 and iobase.c:134-138"
    status := .proven, prop := ``BaseTellDispatch, thm := some ``baseTellDispatch_proven },
  { id := "pyio-base-closed-protocol", pyFile := "Lib/_pyio.py"
    pyFns := ["_PyIOBase_check_closed", "_io__IOBase_isatty_impl", "IOBase._checkClosed", "IOBase.isatty"]
    statement := "Over a closed attribute that is the base property or an override answering a bool, an int, None or an exception (IRet): __enter__ and __iter__ succeed (their result is stated by pyio-iobase-enter-iter), _checkClosed None and isatty() False when closed is falsy; a truthy closed raises ValueError('I/O operation on closed file.'), or ValueError(msg) for _pyio's _checkClosed(msg); an exception from closed propagates, except that C counts an AttributeError as open; C's _checkClosed refuses a msg argument with TypeError. None of them changes the object."
    source := "Doc/library/io.rst (IOBase.closed; IOBase: 'calling any method on a closed stream ... ValueError'); the bodies _pyio.py:473-485, :503-509, :555-557 and iobase.c:197-226, :499-505, :544-550, :680-686"
    status := .proven, prop := ``BaseClosedProtocol, thm := some ``baseClosedProtocol_proven
    notes := "Any object, a truth test that raises, subclasses of AttributeError and the identity of self are stated by pyio-iobase-check-closed-c and pyio-iobase-enter-iter; here AttributeError is the class itself and self is encoded as None. Smoke-tested on 3.15.2: closed returning 2 raises in both; closed raising AttributeError gives None in C and AttributeError in _pyio." },
  { id := "pyio-base-writelines", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase.writelines"]
    statement := "_pyio's IOBase.writelines(lines), over a fallible closed, fallible write calls and an iterator that may raise after its lines: if _checkClosed() fails its exception is raised before any write; otherwise write is called with each line in order until one raises, whose exception propagates with no later line written; if none raises, the iterator's exception propagates, or the result is None."
    source := "Doc/library/io.rst (IOBase.writelines: 'Write a list of lines to the stream'); the body _pyio.py:583-591"
    status := .proven, prop := ``BaseWritelines, thm := some ``baseWritelines_proven
    notes := "C's _io__IOBase_writelines (iobase.c:792-829) differs only by retrying a write that raised EINTR (iobase.c:816-818); the difftest compares both." },
  { id := "pyio-iobase-readline-readahead", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase.readline"]
    statement := "After a non-empty peek, IOBase.readline asks to read through the first newline of what peek returned, but no more than size - len(res) bytes, or simply through the first newline if size is negative; the C and Python twins compute the same number."
    source := "invariant: C accelerator vs pure-Python twin; Lib/_pyio.py:516 ('at most size bytes will be read'); iobase.c:612"
    status := .proven, prop := ``ReadlineReadahead, thm := some ``readlineReadahead_proven
    notes := "States the step 3.15 changed. The whole loop is bounded in pyio-bufferedreader-readline-bound." },
  { id := "pyio-base-stubs", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase._unsupported", "RawIOBase.readinto", "RawIOBase.write", "BufferedIOBase.read",
      "BufferedIOBase.read1", "BufferedIOBase.write", "BufferedIOBase.detach", "TextIOBase.read",
      "TextIOBase.write", "TextIOBase.truncate", "TextIOBase.readline", "TextIOBase.detach"]
    statement := "The eleven _unsupported stubs of RawIOBase (readinto, write), BufferedIOBase (read, read1, write, detach) and TextIOBase (read, readline, write, truncate, detach), for every class name, leave the object unchanged and raise UnsupportedOperation('<class name>.<method>() not supported') in _pyio; C raises UnsupportedOperation('<method>') for the buffered and text ones and a bare NotImplementedError for _RawIOBase.readinto/write."
    source := "Doc/library/io.rst (BufferedIOBase.read1/detach, TextIOBase.detach: 'raise UnsupportedOperation'); the bodies _pyio.py:341-344, :640-654, :676-700, :742-760, :1913-1945 and iobase.c:1023-1034"
    status := .proven, prop := ``BaseStubs, thm := some ``baseStubs_proven
    notes := "Smoke-tested on 3.15.2 with subclasses R, B, T: 'R.readinto() not supported' etc.; io.RawIOBase().write(b) raises NotImplementedError(). The C class difference is the known outcome of bpo-9858 (gh-54067, closed 2015), not a new finding." },
  { id := "pyio-base-close", pyFile := "Lib/_pyio.py"
    pyFns := ["IOBase.close", "IOBase.__exit__", "IOBase.__del__", "IOBase.flush"]
    statement := "IOBase.close() and __exit__() do nothing when the private closed flag is set; otherwise they call self.flush() exactly once (an override's answer, or the base flush's _checkClosed over a fallible closed property), set the flag even when flush raised, and propagate its exception or return None. __del__() reads closed once: AttributeError means return None, any other exception propagates, a true value returns None; on a false one, a class with a _dealloc_warn method (every concrete _pyio stream) has self._dealloc_warn(self) called exactly once, whose exception propagates without close(), and then (or with no such method) close() runs."
    source := "Doc/library/io.rst (IOBase.close: 'Flush and close this stream. This method has no effect if the file is already closed'; IOBase.__del__); the bodies _pyio.py:380-418, :487-489"
    status := .proven, prop := ``BaseCloseSpec, thm := some ``baseCloseSpec_proven
    notes := "_dealloc_warn is an instance method answering a scripted value or exception (pyio_base_diff.py sets it on the instance, logging whether its argument is self). Scope: an exception class named AttributeError is the builtin one, without subclasses. Smoke-tested on 3.15.2: a flush raising KeyError propagates from close() and closed is then True; a second close() returns None; closed raising AttributeError makes __del__ return None, KeyError propagates." },
  { id := "pyio-bufferediobase-readinto", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedIOBase._readinto", "BufferedIOBase.readinto1", "BufferedIOBase.readinto"]
    statement := "BufferedIOBase.readinto(b) and readinto1(b), b a bytearray of n bytes: exactly one call self.read(n) or self.read1(n); its exception propagates; bytes of length at most n are stored at the front of b and their length returned; longer bytes raise ValueError('memoryview assignment: lvalue and rvalue have different structures') with b unchanged; None or an int raise TypeError(\"object of type '...' has no len()\")."
    source := "Doc/library/io.rst (BufferedIOBase.readinto: 'Read bytes into a pre-allocated, writable bytes-like object b and return the number of bytes read'); the body _pyio.py:702-740"
    status := .proven, prop := ``BReadintoSpec, thm := some ``bReadintoSpec_proven
    notes := "Scope: b is a bytearray (the memoryview(b).cast('B') of :730-732 is then the identity on its bytes). Smoke-tested on 3.15.2 for None, 3, b'abc' and b'abcdef' with n = 4." },
  { id := "pyio-rawiobase-read", pyFile := "Lib/_pyio.py"
    pyFns := ["RawIOBase.read"]
    statement := "RawIOBase.read(size) (3.15.2): None, a negative size or a negative float is self.readall(); another float raises AttributeError (no __index__); a size beyond Py_ssize_t raises OverflowError and one of 2**47 bytes MemoryError, before any call; otherwise exactly one self.readinto(b) with len(b) = size: its exception propagates, None is returned, an int k outside [0, len(b)] (len(b) after the call: readinto may resize b) raises ValueError(f'readinto returned {k} outside buffer size {len(b)}'), a bytes answer raises TypeError from the comparison, a view kept by readinto makes the resize raise BufferError, and otherwise the first k bytes of b (what readinto stored, then zeros, then what a resize appended) are returned."
    source := "Doc/library/io.rst (RawIOBase.read: 'If the object is in non-blocking mode and no bytes are available, None is returned'); the body _pyio.py:610-627"
    status := .proven, prop := ``RawReadSpec, thm := some ``rawReadSpec_proven
    notes := "Scope: readall is not overridden. Smoke-tested on 3.15.2: readinto answers None, -1, 5, 2 and b'ab' stored with read(4)." },
  { id := "pyio-rawiobase-readall", pyFile := "Lib/_pyio.py"
    pyFns := ["RawIOBase.readall"]
    statement := "RawIOBase.readall() (3.15.2) always stops: it calls self.read(DEFAULT_BUFFER_SIZE) until the first answer that is not non-empty bytes, and then raises that answer's exception, returns the joined chunks if any, or else returns the falsy answer itself (None, 0 or b''); a truthy int answer raises TypeError(\"can't concat int to bytearray\")."
    source := "Doc/library/io.rst (RawIOBase.readall: 'Read and return all the bytes from the stream until EOF'); the body _pyio.py:629-638"
    status := .proven, prop := ``RawReadallSpec, thm := some ``rawReadallSpec_proven
    notes := "Over BP.readCall: an overriding read, or RawIOBase.read over readinto (pyio-rawiobase-read). Smoke-tested on 3.15.2: chunks then None give the chunks, None alone gives None, b'a' then 0 gives b'a', 0 alone gives 0, b'a' then 3 gives TypeError." },
  { id := "pyio-new-buffersize", pyFile := "Lib/_pyio.py"
    pyFns := ["_new_buffersize"]
    statement := "_new_buffersize(n) == n + max(DEFAULT_BUFFER_SIZE, n // 8) for every n >= 0: FileIO.readall grows its buffer by exactly 131072 bytes below 1 MiB and by an eighth above, so each readinto asks for at least DEFAULT_BUFFER_SIZE bytes."
    source := "the body _pyio.py:1490-1498 and its comment ('Parallels _io/fileio.c new_buffersize', fileio.c:711-728: amortized linear-time growth)"
    status := .proven, prop := ``NewBuffersizeSpec, thm := some ``newBuffersizeSpec_proven
    notes := "C's minimum chunk is SMALLCHUNK (8192, fileio.c:48), not 131072: the twins ask the OS for different read sizes, which no result shows. Difftest pyio_misc_diff.py (3 seeds, 100%)." },
  { id := "pyio-text-encoding", pyFile := "Lib/_pyio.py"
    pyFns := ["text_encoding"]
    statement := "text_encoding(encoding, stacklevel): any encoding other than None comes back unchanged with no warning; None becomes 'utf-8' under sys.flags.utf8_mode and 'locale' otherwise, and then, only under sys.flags.warn_default_encoding, exactly one EncodingWarning(\"'encoding' argument not specified.\") is emitted with stacklevel + 1, whose exception propagates when warnings are errors."
    source := "the docstring _pyio.py:42-54 ('When encoding is not None, this function returns it ... emits an EncodingWarning if encoding is None and sys.flags.warn_default_encoding is true'); the body :55-65"
    status := .proven, prop := ``TextEncodingSpec, thm := some ``textEncodingSpec_proven
    notes := "Difftest pyio_misc_diff.py swaps the sys that _pyio reads for one with each pair of flags (3 seeds, 100%). C's _io.text_encoding (_iomodule.c:477-498) warns before choosing, with the message lacking the final period, and takes stacklevel as a C int (OverflowError for 2**40); cosmetic, not recorded as a finding." },
  { id := "pyio-bufferedrwpair-forward", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedRWPair.read", "BufferedRWPair.readinto", "BufferedRWPair.write",
      "BufferedRWPair.peek", "BufferedRWPair.read1", "BufferedRWPair.readinto1",
      "BufferedRWPair.readable", "BufferedRWPair.writable", "BufferedRWPair.flush",
      "BufferedRWPair.closed"]
    statement := "Over reader and writer objects whose calls may answer anything or raise: read (None asks for -1), readinto, peek, read1, readinto1 and readable read self.reader, and write, writable, flush and closed read self.writer; an unset attribute raises AttributeError(\"'BufferedRWPair' object has no attribute 'reader'\") (or 'writer') with no call; otherwise exactly one call on that object with the same arguments (readinto/readinto1 pass the caller's buffer object itself), and its answer is returned, or its exception raised, unchanged."
    source := "Doc/library/io.rst (BufferedRWPair: 'implements all of BufferedIOBase's methods'); the bodies _pyio.py:1373-1400, :1411-1413"
    status := .proven, prop := ``RWPairForward, thm := some ``rwPairForward_proven
    notes := "Objects and buffers are kept by identity (Ref, Arg.buf); the pair keeps no state besides reader and writer, so a re-entrant call is summed up by its answer. Difftest pyio_rwpair_diff.py (scripted objects that log calls, buffers by identity; 3 seeds x 17000, 100%)." },
  { id := "pyio-bufferedrwpair-close", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedRWPair.close"]
    statement := "BufferedRWPair.close() calls writer.close() then reader.close(), always both; it raises the reader's exception if that raised, else the writer's, else returns None; an unset self.writer raises its AttributeError after reader.close() still ran, an unset self.reader raises its AttributeError."
    source := "Doc/library/io.rst (IOBase.close); the body _pyio.py:1402-1406 (try/finally)"
    status := .proven, prop := ``RWPairClose, thm := some ``rwPairClose_proven
    notes := "C returns what reader.close() returned (bufferedio.c:2421-2438), recorded under pyio-bufferedrwpair-isatty-order. Difftest pyio_rwpair_diff.py." },
  { id := "pyio-bufferedrwpair-isatty", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedRWPair.isatty"]
    statement := "BufferedRWPair.isatty() asks the reader first and returns its answer if truthy, with no call on the writer; otherwise it returns or raises what writer.isatty() gives; an exception of the reader's (or an unset self.reader) propagates with no call on the writer."
    source := "Doc/library/io.rst (IOBase.isatty); the body _pyio.py:1408-1409"
    status := .proven, prop := ``RWPairIsatty, thm := some ``rwPairIsatty_proven },
  { id := "pyio-bufferedrwpair-isatty-twins", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedRWPair.isatty", "bufferedrwpair_isatty"]
    statement := "io.BufferedRWPair.isatty() and _pyio's agree for every answer of the two sides' isatty()."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .refuted, prop := ``RWPairIsattyTwins, thm := some ``rwPairIsattyTwins_refuted
    bug := some "pyio-bufferedrwpair-isatty-order"
    notes := "Reader raising ValueError, writer True: C True (writer first, bufferedio.c:2444-2452), _pyio ValueError (reader first, _pyio.py:1408-1409)." },
  { id := "pyio-bufferedrwpair-init", pyFile := "Lib/_pyio.py"
    pyFns := ["BufferedRWPair.__init__"]
    statement := "BufferedRWPair(reader, writer, size) calls reader.readable(), writer.writable(), BufferedReader(reader, size) and BufferedWriter(writer, size) in that order, stopping at the first that raises (its exception propagates) or the first inquiry with a falsy answer (OSError('\"reader\" argument must be readable.'), then '\"writer\" argument must be writable.'); otherwise it returns None. self.reader holds the object BufferedReader(...) made as soon as it exists (also when BufferedWriter(...) then raises), self.writer the one BufferedWriter(...) made; an attribute not reached keeps its old value."
    source := "Doc/library/io.rst (BufferedRWPair: 'reader and writer are RawIOBase objects that are readable and writeable respectively'); the body _pyio.py:1359-1371"
    status := .proven, prop := ``RWPairInit, thm := some ``rwPairInit_proven
    notes := "The two constructors are fallible calls here that make a new object by identity; their bodies are BP2.init (pyio-buffered-py-init-success). C checks with _PyIOBase_check_readable (UnsupportedOperation 'File or stream is not readable.', only for an answer other than True; the family of pyio-buffered-init-inquiry-truthy). Difftest pyio_rwpair_diff.py swaps _pyio.BufferedReader/BufferedWriter for scripted calls that make new objects, and reports self.reader/self.writer by identity." }
]

end PyLean.PyIO
