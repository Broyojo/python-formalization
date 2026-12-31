# Review of Python/errors.c, branch next33land: 81 FAITHFUL, 4 HOLLOW (85 rows)
All four HOLLOW rows are false English sentences. I found no wrong mirror and no false Lean law; the laws are `<->` with the whole result state.

## HOLLOW
1. _PyErr_ProgramDecodedTextObject, PyErr_ProgramTextObject, PyErr_ProgramText (errors-syntax-text).
   Sentence: "NULL is the answer, and the exception on the way is dropped, for ... a file with fewer lines".
   Input: file `# coding: utf-8\n# \xff\n`, line 3 (or 9). C: NULL and UnicodeDecodeError still set (run on 3.15.2, t6.py).
   Cause: encoding found, so no PyErr_Clear() (:2083-2086); err_programtext() returns NULL at EOF without a clear (:2019-2023).
   TextOf keeps the state (`Null y s`), so the law is right. The failed lseek() is the same by the source (:2088-2092), not run.
   Mend: say that for a missing line and a failed lseek() an exception that the tokenizer left stays set.
2. _PyErr_WriteUnraisableDefaultHook (errors-unraisable-default).
   Sentence: "so that the caller sees the SystemError '<built-in function unraisablehook> returned NULL without setting an exception'".
   Input: `sys.__unraisablehook__(U((None,)*5))` in a loop, sys.stderr whose write() raises (t4.py). Call 1 has this text,
   calls 2 to 12 have 'error return without exception set' (the specialized call does not go through _Py_CheckFunctionResult()).
   Mend: "a SystemError of the caller, whose text depends on how it calls". The difftest only uses PyObject_CallOneArg().

## Notes on FAITHFUL rows (English to mend)
- PyErr_SyntaxLocationEx, PyErr_SyntaxLocation: "a name that cannot be decoded count[s] as no filename" is wrong by the source
  (:1941-1943): the clear also drops the exception that was to be located, and NULL is used next. The law says CRASH, rightly.
  Not HOLLOW because UTF-8 with surrogateescape decodes every name; only MemoryError or another platform gets there. Not run.
- write_unraisable_exc_file: `__module__` that is no str gives `<unknown>M: 1`, without '.', when the C printer runs (run). The
  sentence "`__module__` and '.', ... '<unknown>' in the place of each of the two" can be read as `<unknown>.M`.
- PyErr_GivenExceptionMatches: "an exception as x matches only when e is no exception and is x itself" cannot happen; say "never".
- PyErr_Restore: "no context is set" holds for v; a TypeError made on the way goes through PyErr_SetObject() and gets one.
- PyErr_SyntaxLocationObjectEx: in a damaged file (above) the left exception makes the test for `msg` fail, by the source of
  PyObject_GetOptionalAttr(), so a ValueError gets no msg. The law and Syn/Real.lean have it; the English does not say it.
- PyErr_NoMemory: "without a context" means that it sets none; the last-resort object may keep one of an earlier use (source only).

## Difftests
- corelibs_exm: the answer of _PyErr_SetModuleNotFoundError() is not compared (both sides write 0). The entry does not say so.
- Syn/Real.lean: "a file of one line behind a byte order mark is not checked" is true for comments only: `\xef\xbb\xbfx\xff\n`
  leaves UnicodeDecodeError set (run). The generator begins every line with '#', so it does not see this.

## Exclusion
_PyErr_FiniTypes: `internal-bootstrap:` is allowed and true (called only from finalize_interp_types(), pylifecycle.c:2076).

## Bug record errors-programtext-exception-left
Reproduces. It should add the NULL case (item 1), which breaks the quoted sentence of the documentation more directly, and that the
byte order mark case also occurs with one line. "Main does not do it" fits main's source: _PyTokenizer_FindEncodingFilename()
(Parser/tokenizer/reader.c:830-851) reads only the encoding. I did not run main.

## Possible other CPython bugs (main's errors.c has the same code)
- The default hook returns NULL without an exception for exc_type None after a failed print (:1528-1530).
- PyErr_SyntaxLocationEx() uses a NULL exception when the file name cannot be decoded; no input for it is known here.

## Not checked
No Lean, lake or difftest was run; proofs and Wrong.lean were read in part (statements, not each proof). Not run: signal handlers, the end of the
process in NormalizeException, _PyErr_ChainExceptions() (not exported), the stack limit, Windows parts, free-threaded builds.
Exs/Real.lean, Exs/Diff.lean, Exs/Wrong.lean, corelibs_exs.py and its shim were hardly read. No search of the issue tracker.
