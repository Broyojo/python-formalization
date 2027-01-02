# rev36A: ctypes/__init__ (30), pathlib/_os (12), timeit (8)
49 FAITHFUL, 1 HOLLOW.

## HOLLOW
- LibraryLoader.__getitem__ (ctypes-library-functions). `CtpEntry : V x T` has a text as the name. Run on 3.15.2: cdll[None],
  cdll[5], cdll[b"libm.so.6"], cdll[Path("libm.so.6")], cdll[("a",)] are each a TypeError "attribute name must be string, not 'KIND'".
  These are usual wrong types (CDLL itself takes a path-like name), and `getattr(self, str(name))` or `getattr(self, os.fspath(name))`
  passes. The frame says "a name that is looked up as an attribute is a text, as Python has it": true of __getattr__, not of a
  subscript. Mend: name as V, ask getattr for a text and give this TypeError for the rest (badNameX of Ut/Kinds.lean has the text,
  cut at 200 bytes); add the kinds to CT.entry, which draws "libc" and "a b" only, and a wrong function with str().

## Exclusions (7): all right
- WINFUNCTYPE, CDLL._load_library of nt, WinError, DllGetClassObject, DllCanUnloadNow: each under `if _os.name == "nt"`, lines as cited.
- _fcopyfile (posix._fcopyfile, macOS only), copyfile2 (_winapi only): None on Linux. copyfileobj still covers a module with _fcopyfile.

## Asked in the task
- "(1,) as cls" taken out of the difftest: POINTER((1,)) is an AttributeError "'tuple' object has no attribute '__name__'". The
  frame names it: an attribute of a tuple, list, dict, bytes or float is a question to the outside. Nothing ordinary is lost.
- "Duplicate keywords": Python cannot pass one name twice. Nothing is lost.
- Two OverflowError texts: said in the notes of timeit-timer-init, not in the statement. In my run the second call of reindent() in
  the process already gave "Python int too large to convert to C ssize_t". So the text in the law is that of a first call only; the
  note's "often enough" is true but sounds rarer than it is. Only reindent() called by hand with such an indent sees it.

## Notes, not HOLLOW
- ensure_distinct_paths / ensure_different_files: errno, filename and filename2 are seen only through str() of the error; the notes say so.
- vfsopen: a float as mode is a TypeError in Python ("argument of type 'float' is not a container or iterable"); the entry leaves it out by name.
- ARRAY(5, 3) is 15, left out by name.
- TypeError(init): only the text str(init), not the object in args; the frame says so.
- ctypes-reprs has Law CtpAddr twice, for c_char_p and c_wchar_p: two functions with the same body, and the entry says so.

## CPython
- textlibs-ctypes-cdll-bytes-name: the cause at :447 and the NEWS text were read; main of today has the same test (see report). The
  record's runs on 3.12 and 3.13 were not repeated.
- No new bug found.

## Not checked
- No build, audit or difftest was run. The helper laws from other modules (callV, readP, ordM, loop, withO, stripM, repA) were read in
  part or taken as reviewed. The wrong-function files were only sampled. The AIX, .fwork, sizeof(wchar_t) == 2 and 32-bit
  branches were compared with the source by reading only.
