# Review revYB: Rsc, 30 rows of Python/pythonrun.c (29 FAITHFUL, 1 HOLLOW)

## HOLLOW: _Py_SourceAsString (:1626, runsrc-source)
- Source :1650-1654: PyObject_GetBuffer, PyBytes_FromStringAndSize, then PyBuffer_Release(&view), also when the copy fails.
- The model (source_, view), SourceSays and the English never mention the release. corelibs_rsc_shim.c:163 has
  `#define PyBuffer_Release(v) ((void)0)` and no text names it. The frame says "Each call is told with its arguments, in its order", which is false here.
- Wrong function that passes: the same body without PyBuffer_Release.
- Inputs that show it (run on python3 3.15.2): `a = array.array('b', b'x = 1'); exec(a); a.append(1)` works, and has to be a
  BufferError if the export stays; a class with `__buffer__` and `__release_buffer__` has the latter called by exec() and, for a
  source with a null byte, by compile() before the SyntaxError is seen. It is Python code, so it is not "references".
- Mend: a step `release o` between newBytes and its check, on both ways; tell it in the shim; a wrong function without it;
  the array and the `__release_buffer__` program in corelibs_rsc_check.py; one sentence in the entry.

## Exclusion of PyOS_CheckStack (:1682)
- True: Include/pythonrun.h:24-26 defines USE_STACKCHECK for WIN32 only, and the body is inside `#if defined(USE_STACKCHECK)`. `platform:` holds.

## Stand-ins
- Apart from PyBuffer_Release, each stand-in tells its call or aborts on other constants ("__main__", "rb", "exec", PyBUF_SIMPLE, NULL encoding and prompts).
- here_preprocess aborts on NULL flags, but the model's `preprocess` has no flags field: that they are handed on is only in the comment of Num.
- _PyArena_Free, fclose, rewind, fprintf as calls that cannot fail: said in the frame and allowed; C ignores their answers too.
- Outside calls that answer anything: said in the frame; the programs run the real callees on ordinary paths.

## Small notes, not HOLLOW
- The body of run_eval_code_obj in 3.15.2 has no recursion reset and no KeyboardInterrupt flag; _PyRun_SimpleFile has no `__cached__`. Nothing is missing there.
- A NULL filename for the `const char *` functions is not named as outside (PyUnicode_DecodeFSDefault would read it).

## Possible CPython oddities (read in 3.15.2 only, main not checked, no search made)
- PyRun_FileExFlags prints a decoding failure and returns NULL with no exception set.
- _PyRun_SimpleFile leaves fp open with closeit when set_main_loader fails for source, or when no arena can be had.

## Not checked
- No build, audit or difftest was run; the proofs and Wrong.lean were only skimmed (the theorem list has a NAME_det for each function).
- Real linecache failures, Windows, and the exprint-* rows.
