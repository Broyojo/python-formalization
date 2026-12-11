import PyLean.Registry
import PyLean.PyIO.FileIOInit

/-! Registry entries for `_pyio.FileIO` (`PyIO/FileIO.lean`). -/

namespace PyLean.PyIO

open PyLean.Registry PyLean.PyIO.FIO

def scopeNote : String :=
  "Scope (stated in PyIO/FileIO.lean): an exact FileIO (no subclass overriding closed, flush, tell or readall); a POSIX build as on the pod (_setmode None, no O_BINARY/O_NOINHERIT, O_CLOEXEC present so os.set_inheritable is never called; Linux flag values); the repr of the file object, closefd and source given as strings. Every os function is a scripted field of Env that answers or raises any exception (classified BlockingIOError / other OSError with errno / non-OSError) and every call is logged with its arguments; the opener and warnings.warn answer a new self (re-entry). Difftest difftest/pyio_fileio_diff.py swaps _pyio.os and warnings.warn for recording stand-ins, builds the object with FileIO.__new__ and its attributes from the case, runs one method and compares answer/exception, every call with arguments, and every attribute afterwards."

def fileIOEntries : List Entry := [
  { id := "pyio-fileio-init", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.__init__"]
    statement := "FileIO.__init__(file, mode, closefd, opener), end to end for every state (fresh or re-initialised), argument, os answer and re-entrant opener/warnings.warn: a held fd >= 0 is closed first when closefd is truthy (_stat_atopen None, _fd = -1 even if os.close raises, whose exception propagates); a float file raises TypeError('integer argument expected, got float'); a bool file calls warnings.warn('bool is used as a file descriptor', RuntimeWarning, 2) and is used as its int; then the first failing rule in order raises: negative descriptor ValueError('negative file descriptor'), non-str mode TypeError('invalid mode: M'), a character outside xrwab+ ValueError('invalid mode: M'), not exactly one of rwax (with repeats) or several '+' ValueError('Must have exactly one of create/read/write/append mode and at most one plus'); the mode sets attributes only to True (a re-init keeps earlier ones) and the flags 192/0/576/1088 | O_RDWR/O_RDONLY/O_WRONLY by the resulting attributes | O_CLOEXEC; for a name a falsy closefd raises ValueError('Cannot use closefd=False with file name'), else os.open(file, flags, 0o666) or opener(file, flags) with the file object __init__ was given (logged with the call) (non-int TypeError('expected integer from opener'), negative ValueError('opener returned N')); then _closefd, os.fstat stored, a directory IsADirectoryError('[Errno 21] Is a directory: R'), name = file, and for appending os.lseek(fd, 0, SEEK_END) ignoring only an OSError with errno ESPIPE; any exception in the try drops _stat_atopen and closes the owned descriptor once, last (its exception replaces the first); on success _fd = fd."
    source := "the docstring _pyio.py:1512-1527 and Doc/library/io.rst (FileIO); the body :1529-1641"
    status := .proven, prop := ``InitSpec, thm := some ``initSpec_proven
    notes := "Model init/initArgs/initMode/initOpen/initAfter/initTry (PyIO/FileIO.lean) mirror :1529-1641 in order; the statement restates the checks as the rule list initRules (first failing raises), the attributes and flags as the table modeAttrs with numeric Linux flags (initMode_eq proves the if-chain's unbound-flags branch unreachable: exactly one of rwax is present), and the try body as openSpec/afterSpec/finishSpec. Smoke-tested on 3.15.2 through the difftest (real _pyio with os swapped): IsADirectoryError message, ESPIPE ignored on append, opener True accepted as fd 1, re-init with an earlier readable mode giving O_RDWR. Wrong functions that fail: os.open(os.devnull, flags, 0o666) or opener(None, flags) (the logged file differs for any other file); checking '+' count before characters (rule order), resetting attributes on re-init (modeAttrs keeps earlier Trues), closing a passed-in descriptor on failure (owned none), letting the first exception win over os.close's, ignoring every OSError on append (only errno 29), O_RDONLY for 'w' after an 'r' init. " ++ scopeNote },
  { id := "pyio-fileio-read", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.read"]
    statement := "FileIO.read(size), for every state, size and os answers: closed raises ValueError('I/O operation on closed file.'), then not readable UnsupportedOperation('File not open for reading'), with no call; None or a negative int is readall(); another object is compared with 0 (its exception propagates; true is readall()); otherwise one os.read(fd, size) with size as given, whose bytes are answered, a BlockingIOError becoming None and any other exception propagating."
    source := "the docstring _pyio.py:1686-1697; the body :1698-1705"
    status := .proven, prop := ``ReadSpec, thm := some ``readSpec_proven
    notes := "Wrong functions that fail: readall for size 0 (0 is not negative); catching every OSError as None (only BlockingIOError); checking readable before closed; passing size through int(). Non-int sizes are modelled (-1.5 reads all, 2.5 reaches os.read, 'x' raises the comparison TypeError). " ++ scopeNote },
  { id := "pyio-fileio-readall", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.readall"]
    statement := "FileIO.readall(), for every state, os.lseek and sequence of os.readinto answers: the closed, unreadable and missing-_stat_atopen refusals with no call; the buffer size DEFAULT_BUFFER_SIZE for no stat or st_size <= 0, else st_size + 1, and above 64 KiB st_size - pos + 1 when os.lseek(fd, 0, SEEK_CUR) answers pos <= st_size (an OSError keeps st_size + 1, other exceptions propagate); os.readinto on the unfilled tail until it stores nothing or raises, growing by _new_buffersize when full; BlockingIOError answers None with nothing read, else the bytes so far; other exceptions propagate; the assertion never fires and every view is non-empty; and for a file whose st_size is its remaining length n > 0 an os.readinto storing it at once makes exactly two calls (views n+1 and 1) and answers it (the design note :1723-1726)."
    source := "the docstring _pyio.py:1708-1717 and the comment :1723-1726; the body :1718-1751"
    status := .proven, prop := ``ReadallSpec, thm := some ``readallSpec_proven
    notes := "readLoop_inv proves bytes_read < len(result) throughout (via _new_buffersize's growth, pyio-new-buffersize), so the AssertionError branch is unreachable and dropped from the equation. Wrong functions that fail: None on BlockingIOError after some bytes (bytes so far must be answered); bufsize st_size without +1 (three calls in the two-call case); catching non-OSError from lseek; resizing only when strictly over. " ++ scopeNote },
  { id := "pyio-fileio-readinto-write", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.readinto", "FileIO.write"]
    statement := "FileIO.readinto(buffer) and FileIO.write(b), for every state, buffer and os answer: closed raises the closed ValueError, then not readable (writable) UnsupportedOperation('File not open for reading'/'writing'), with no call and the buffer untouched; otherwise one os.readinto(fd, buffer) with the caller's buffer itself (identity and contents logged) / os.write(fd, b), whose count is answered, a BlockingIOError (any errno) becomes None, any other exception propagating unchanged; the caller's buffer then holds what os.readinto stored in it (also when it raised)."
    source := "the docstrings _pyio.py:1754, :1763-1768; the bodies :1755-1760, :1769-1774"
    status := .proven, prop := ``ReadintoWriteSpec, thm := some ``readintoWriteSpec_proven
    notes := "Wrong functions that fail: os.readinto(fd, bytearray(len(buffer))) returning its count (another identity in the log, and the caller's buffer keeps its old contents); returning 0 on BlockingIOError; swallowing every OSError; checking writable for readinto. The difftest passes a bytearray, logs `buf is caller's` and its contents at the call, lets the stand-in store bytes and then answer or raise, and compares the buffer afterwards. " ++ scopeNote },
  { id := "pyio-fileio-seek", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.seek"]
    statement := "FileIO.seek(pos, whence) raises TypeError('an integer is required') for a float position before anything else, even on a closed file; then the closed ValueError; otherwise one os.lseek(fd, pos, whence) with both as given, its answer or exception."
    source := "the docstring _pyio.py:1777-1787; the body :1788-1791"
    status := .proven, prop := ``SeekSpec, thm := some ``seekSpec_proven
    notes := "Wrong functions that fail: the closed check before the float check; converting whence to 0. " ++ scopeNote },
  { id := "pyio-fileio-tell", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.tell"]
    statement := "FileIO.tell() raises the closed ValueError with no call on a closed file, otherwise makes one os.lseek(fd, 0, SEEK_CUR) whose answer or exception is the result."
    source := "the docstring _pyio.py:1794-1796; the body :1797-1798"
    status := .proven, prop := ``TellSpec, thm := some ``tellSpec_proven
    notes := "Wrong functions that fail: os.lseek(fd, 0, SEEK_SET); answering 0 when closed. " ++ scopeNote },
  { id := "pyio-fileio-truncate", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.truncate"]
    statement := "FileIO.truncate(size): closed raises the closed ValueError, then not writable UnsupportedOperation('File not open for writing'), no call; size None takes tell() (one os.lseek(fd, 0, SEEK_CUR), exception propagates); then one os.ftruncate(fd, size): its exception propagates with the object unchanged, otherwise _stat_atopen becomes None and size is answered (the object given, or the position)."
    source := "the docstring _pyio.py:1801-1805; the body :1806-1812"
    status := .proven, prop := ``TruncateSpec, thm := some ``truncateSpec_proven
    notes := "Wrong functions that fail: dropping _stat_atopen before ftruncate succeeds; answering the new position; moving the position. " ++ scopeNote },
  { id := "pyio-fileio-close", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.close"]
    statement := "FileIO.close(): a closed file is left alone with no call; otherwise _stat_atopen becomes None, os.close(fd) is called once exactly when closefd is truthy and fd >= 0, and the object is closed in every case (finally: IOBase.close), even when os.close raised, whose exception then propagates; _fd is kept."
    source := "the docstring _pyio.py:1815-1819 ('close() may be called more than once without error'); the body :1820-1826 and IOBase.close :390-398"
    status := .proven, prop := ``CloseSpec, thm := some ``closeSpec_proven
    notes := "Wrong functions that fail: leaving the object open when os.close raises; closing fd -1; resetting _fd. " ++ scopeNote },
  { id := "pyio-fileio-seekable", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.seekable"]
    statement := "FileIO.seekable(): closed raises the closed ValueError with no call; a cached _seekable is answered with no call; otherwise tell() runs one os.lseek(fd, 0, SEEK_CUR): success caches and answers True, an OSError (any subclass) caches and answers False, any other exception propagates with nothing cached."
    source := "the docstring _pyio.py:1829; the body :1830-1838"
    status := .proven, prop := ``SeekableSpec, thm := some ``seekableSpec_proven
    notes := "Wrong functions that fail: not caching; caching False on a non-OSError; re-asking when cached. " ++ scopeNote },
  { id := "pyio-fileio-inquiries", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.readable", "FileIO.writable", "FileIO.fileno"]
    statement := "FileIO.readable(), writable() and fileno() raise ValueError('I/O operation on closed file.') on a closed file and otherwise answer _readable, _writable, _fd unchanged."
    source := "the docstrings _pyio.py:1841, :1846, :1851; the bodies :1842-1843, :1847-1848, :1852-1853"
    status := .proven, prop := ``InquirySpec, thm := some ``inquirySpec_proven
    notes := "Wrong functions that fail: answering when closed; fileno -1 when closed. " ++ scopeNote },
  { id := "pyio-fileio-isatty", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.isatty"]
    statement := "FileIO.isatty() raises the closed ValueError with no call on a closed file, otherwise makes one os.isatty(fd) whose answer or exception is the result."
    source := "the docstring _pyio.py:1856; the body :1857-1858"
    status := .proven, prop := ``IsattySpec, thm := some ``isattySpec_proven
    notes := "Wrong functions that fail: answering False when closed; using the stat shortcut. " ++ scopeNote },
  { id := "pyio-fileio-isatty-open-only", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO._isatty_open_only"]
    statement := "FileIO._isatty_open_only(): no closed check; AttributeError when _stat_atopen was never set; False with no call when the stat taken at open is not a character device; otherwise (stat None, or a character device) one os.isatty(fd), its answer or exception."
    source := "the docstring _pyio.py:1861-1870; the body :1871-1873"
    status := .proven, prop := ``IsattyOpenOnlySpec, thm := some ``isattyOpenOnlySpec_proven
    notes := "Wrong functions that fail: a closed check; False for a character device; skipping os.isatty when stat is None. " ++ scopeNote },
  { id := "pyio-fileio-mode", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.mode"]
    statement := "The FileIO.mode property, for every combination of attributes: 'xb' when created, 'ab' when appending, 'rb' when only readable, 'wb' when not readable, and for a readable and writable plain file 'wb' when it truncated and 'rb' otherwise; with '+' exactly when readable and (created, appending or writable)."
    source := "the docstring _pyio.py:1882; the body :1883-1902 (3.15: the truncate distinction)"
    status := .proven, prop := ``ModeSpec, thm := some ``modeSpec_proven
    notes := "Checked over all 32 attribute combinations. Wrong functions that fail: 'rb+' for 'w+' (the 3.14 body); 'xb' without '+' when readable. " ++ scopeNote },
  { id := "pyio-fileio-blksize", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO._blksize"]
    statement := "FileIO._blksize: AttributeError when _stat_atopen was never set, DEFAULT_BUFFER_SIZE (131072) when it is None or its st_blksize is 0, st_blksize otherwise."
    source := "the body _pyio.py:1667-1675"
    status := .proven, prop := ``BlksizeSpec, thm := some ``blksizeSpec_proven
    notes := "Wrong functions that fail: 0 for st_blksize 0; DEFAULT for a missing attribute. " ++ scopeNote },
  { id := "pyio-fileio-check-rw", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO._checkReadable", "FileIO._checkWritable"]
    statement := "FileIO._checkReadable() / _checkWritable() raise UnsupportedOperation('File not open for reading' / 'writing') exactly when _readable / _writable is false and return None otherwise, without a closed check."
    source := "the bodies _pyio.py:1677-1683"
    status := .proven, prop := ``CheckRWSpec, thm := some ``checkRWSpec_proven
    notes := "Wrong functions that fail: a closed check first; honouring _checkWritable's msg argument. " ++ scopeNote },
  { id := "pyio-fileio-getstate", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.__getstate__"]
    statement := "FileIO.__getstate__() raises TypeError('cannot pickle ' + repr(type(self).__name__) + ' object') for every class name, repr being str.__repr__ (UnicodeObj.unicodeRepr: quote choice and escapes); so printable-ASCII names without quote or backslash appear in single quotes, a name with ' and no \" in double quotes (a'b gives \"a'b\"), and a\\b as 'a\\\\b'."
    source := "the body _pyio.py:1649-1650"
    status := .proven, prop := ``GetstateSpec, thm := some ``getstateSpec_proven
    notes := "Wrong functions that fail: a fixed 'FileIO' name for subclasses (first conjunct at any other name); f\"'{name}'\" instead of !r (the a'b and a\\b conjuncts); always double quotes (the printable-ASCII conjunct); returning a dict. Smoke-tested on 3.15.2 for FileIO, a'b, a\"b, a'\"b, a\\b, '', x\\ty, U+1F600, U+0378; the difftest runs __getstate__ on subclasses with such names and compares the message. " ++ scopeNote },
  { id := "pyio-fileio-repr", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO.__repr__"]
    statement := "FileIO.__repr__(): '<cls [closed]>' when closed; else '<cls name=R mode=M closefd=C>' with R the repr of name when set, and '<cls fd=N mode=M closefd=C>' when name is unset (the AttributeError caught); M the repr of the mode property, C the repr of closefd as stored."
    source := "the body _pyio.py:1652-1664"
    status := .proven, prop := ``ReprSpec, thm := some ``reprSpec_proven
    notes := "Wrong functions that fail: closefd shown as a bool; fd shown when name is set. " ++ scopeNote },
  { id := "pyio-fileio-dealloc-warn", pyFile := "Lib/_pyio.py"
    pyFns := ["FileIO._dealloc_warn"]
    statement := "FileIO._dealloc_warn(source): exactly when fd >= 0, closefd is truthy and the file is not closed, one warnings.warn(\"unclosed file <repr(source)>\", ResourceWarning, stacklevel=2, source=self) whose changes to the object are kept and whose exception propagates; otherwise no call."
    source := "the body _pyio.py:1643-1647"
    status := .proven, prop := ``DeallocWarnSpec, thm := some ``deallocWarnSpec_proven
    notes := "Wrong functions that fail: warning for closefd=False; stacklevel 1; dropping source=self. " ++ scopeNote }
]

end PyLean.PyIO
