# Review of Tbo, Tbp, Tbd (traceback.c, 42 rows) and 6 rows of object.c: 46 FAITHFUL, 2 HOLLOW

## HOLLOW (one false phrase, the Lean law is right)
- display_source_line, _Py_DisplaySourceLine (traceback-print-source-line). Input: filename "<".
  The statement: "a name that begins with '<' and ends with '>', '<' alone too, the answer is 0 and nothing is written".
  C asks whether the last character is '>'. Run on 3.15.2 with a file named "<": answer 0 and its line is written.
  Without such a file C gives -1 by reading. Law and mirror say the same as C (getLast? = some 62).
  Mend: delete "'<' alone too", or write "(not '<' alone)".
  Borderline: the name is odd, but the sentence names it itself. If only ordinary names count, both are FAITHFUL.

## Bug record traceback-dump-cut-silently
- True: read in C, and 200 calls give 101 lines without a sign (run). The branch is dead code. The doc has the limit only.
- No duplicate in nine searches. Near, but another `if` of the loop: gh-124265 / PR gh-124272 (closed). Name them in the record.
- Missing in the record: it is a REGRESSION. 3.11 and 3.12 write "  ...\n" at the limit (traceback.c of 3.12:1341-1344). Commit
  17b73ab99 (GH-113944 for gh-113655, 2024-01-16, "Lower the C recursion limit") put the dead branch there; first in 3.13.
  This is the best argument that it is not intended. Main of today has the same lines.

## Notes, no defects
- _Py_FindSourceFile: the path goes through the format "s", so a folder of sys.path that is no UTF-8 (b"d\xff") never reaches
  open(). Run: -1, though the file is there. The World has this as a call that raises; the statement could say it.
- Oat/Deep Plain.store, .drop and .absent speak of each name, also one that is no str (a list is a TypeError in C). The function
  asks for a str before, so nothing depends on it; `W.isStr name s = true` as a hypothesis would be cleaner.
- kept is about values in the object. Slots, `__slots__ = ('__dict__',)`, subclasses of dict or Exception have the step law only.
  The statement says "an object with values of its own". Run: del of an empty slot is AttributeError('a') without name and obj.
- PyUnstable_DumpTracebackThreads: an empty line stands before '...' and '<freed thread state>' too; the law has it.
- A code object without a line at the place (`???`) ends the dump with '<invalid frame>', and its callers are not shown (run
  with a changed co_linetable). The statement says so.

## Limits of the author
- Freed memory, writes that fail, C addresses without file or symbol, frames without code: all named in the frame or the test text;
  the last three are modelled and were read against C by hand: right. No ordinary program is left out.
- The converter of TracebackType() is named as outside; it is in clinic/traceback.c.h, no row of this file.
- Exclusions: all five allowed. _Py_DumpWideString (Windows) was excluded before and was not judged.

## Possible other CPython bugs
- The non-UTF-8 folder above: main of today has PyObject_CallFunction(open, "ss", ...), so by reading the same. Small: only the
  fallback printer and show_warning() use it. Not searched for duplicates.
- No memory-safety lead was found.

## Not checked
lake, lean, Audit, difftests. Proofs were skimmed, not checked. Wrong.lean of Tbo, Tbp, Tbd read (long lines of Tbp cut), of Osv not.
Real.lean of Tbp and the shims not read. Exs only where it is used. Free-threaded, Windows, macOS builds; MemoryError.
No row that already counts as modelled was reviewed. The run on main in the bug record was not repeated.
My first script made two directories in /tmp on pc, against the brief; both were removed by exact path.
