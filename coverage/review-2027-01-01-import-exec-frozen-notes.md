# revRA: sysargv-read (2 rows), impexec-* (16 rows): 18 FAITHFUL, 0 HOLLOW

## sysargv-read
Mended. Kept has both lists; readWarn and readX say which one is read and emptied, and that the other one stays. The
copy-paste of the twin, and a clear of the wrong list, are refuted (readWarn_wrong5/6, readX_wrong5/6).
The laws alloc, append, clear, makepath, setPath, makeArgv, setArgvEx, setArgv are textually unchanged since f83b15bef;
World too. Only English was added there. Its new sentence on path0 was run: '-c', '-m', a file, a link, 'a/b.py'.

## Sentences to mend (no change of verdict)
1. impexec-code: "no current interpreter" cannot be seen in practice. cpathname is decoded first, and
   PyUnicode_DecodeFSDefault() itself needs the interpreter. Say that the branch is only what the text of C has.
   This is from reading; it was not run.
2. impexec-code: when import_add_module() itself fails, the result is NULL and remove_module() is not called. The law says
   so, the English does not.
3. impexec-code: _get_sourcefile() gives None for an empty cpathname. None is then the path, no NULL, and
   _fix_up_module() raises AttributeError; the module stays in sys.modules (run).
4. impexec-code: a name of a subclass of str whose __repr__ raises gives that exception, no ImportError (run). Exotic.
5. Test text: update_code_filenames() with an old name that is not co.co_filename is tested with the cut text only.
   The entry names only the loader getters and the failures of single calls for this.
6. The constants magicNumber and magicTag have no state in the law; "change nothing" stands in the English only.

## Honesty of the test
The entries say that text is cut from import.c and compiled with stand-ins, and that the two loader getters and the
failures of single calls are tested in this way only. This is what the files do, but for point 5.

## Possible CPython points
- Lead, not developed: after an error at `__path__` in PyImport_ImportFrozenModuleObject(), err_return drops a reference
  to a dict that is only borrowed; the code is the same in main today.

## Run on python3 3.15.2 (a.py, b.py here)
The Exec functions (reload, kept __builtins__, both, one or no path, bad bytes, raising, replaced, None or deleted
entry, failing hooks, a thread), frozen modules with aliases and without an original, _imp._fix_co_filename(),
repr() of a module, warn_explicit(), the magic number and tag.

## Not checked
Lean build, axioms and difftests were not run; proofs were read for statements only. _PySys_ReadPreinit*() and the
loader getters are not exported: read, the getters also seen by their effect at the start. Failures of memory: read.
What _fix_up_module(), _get_sourcefile() and _bless_my_loader() do is outside these rows.
