# Re-review MA: codeobject.c (5 rows), sysmodule.c (20 rows): 25 FAITHFUL, 0 HOLLOW

All nine points that failed before are mended in the law or, where only a sentence was wrong, in the sentence.

## Sentences to correct (no change of verdict)
- sysoptions-reset: "When PyList_SetSlice() fails, as it can only for lack of memory, its exception stays set; this is left out of the law." It cannot fail here.
  The whole list is deleted, so list_ass_slice_lock_held() takes the branch Py_SIZE(a) + d == 0, calls list_clear() and returns 0 (Objects/listobject.c:1010-1017), before any allocation.
  The last review asked for this sentence, wrongly. Mend: drop it, or say that emptying a list never fails. The law is right as it is. Judged a note because no ordinary input is concerned.

## Notes
- codenew-positional, codenew-replace: that _PyCode_New() lets the TypeError out at a frozenset is said in English and tested; the law only hands the exception to World.new. codemake-new has PySequence_Tuple() as a step that can fail, without the exception that is set.
- syshook-breakpoint: World.warn does not get the exception that is set, so _PyErr_Clear() at the label warn shows only in the answer. The same pattern was mended in syswrite-*.
- syshook-breakpoint: a module path or attribute that is no UTF-8 (b'\xff.a', b'os.\xff') gives a UnicodeDecodeError, not the warning (run). The law has it, the English only by "another exception comes out".
- syssettings-sizeof: the texts of the TypeErrors are proved in Syg/Parse.lean for twelve calls over the model of getargs-kw-format (proven); they are not part of the registered proposition, which fixes format and keywords.
- codenew-*: that tuples have fewer than 2 ** 31 items is said in the frame of codeparts-* but not here.
- syssettings-switch-interval: a 32-bit Linux has a 32-bit unsigned long too; only Windows is named.

## Possible CPython bugs (all on record already; GitHub not read by me)
- code.replace() with a name that is no str: bugs/corelibs-code-nonstr-name-leaves-typeerror.yaml; reproduced on 3.15.2.
- sys.setswitchinterval(nan), (inf): bugs/corelibs-sys-setswitchinterval-out-of-range.yaml; not run again.
- A replaced sys.flags can be read past its end; known from the last review, not developed.

## Run on 3.15.2 (small scripts)
- code.replace() and types.CodeType(): names that are no str in each list, before and after a match, with and without a frozenset, nested; each of the seven negative numbers; firstlineno -1; str subclasses.
- %T and tp_name: builtins, main, nested, local, static and spec types; the module part of tp_name against __module__ for 1051 loaded types.
- breakpointhook(): 15 values of the variable, and some with -E, -I and -W error.
- getsizeof(): nine ways to call it, twelve answers of __sizeof__ with no default, None and a keyword default; the pre-header of eleven objects.
- setswitchinterval(): 16 values. set_int_max_str_digits(): the old and the new sys.flags.
- PySys_WriteStdout() and PySys_FormatStdout(): 999, 1000, 1001 bytes, failing first, second and both writes, a cut inside a character, \xff, None.

## Not checked
- No lake, lean or difftest run; no sorry, axiom or native_decide was found by a search of these files. That the proofs compile is not checked here.
- Read only: an exception that is set before PySys_Write*/Format*, sys.stderr, a NULL dict of sys, no thread state, lack of memory, Windows, debug and free-threaded builds, sys.flags that is no tuple.
- The shims in C were not read.
