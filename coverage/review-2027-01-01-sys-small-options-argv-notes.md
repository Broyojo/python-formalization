# Review PA: Python/sysmodule.c, sysquick-* and sysargv-* (28 rows: 26 FAITHFUL, 2 HOLLOW)

The brief says 30 rows (20 + 10). The methods tsv has 28 with these ids: 18 sysquick-*, 10 sysargv-*. No other row names them.

## HOLLOW
1. _PySys_ReadPreinitWarnOptions (:3122) and 2. _PySys_ReadPreinitXOptions (:3140), one cause.
   - readWarn_ and readX_ (Sag/Model.lean) get one unnamed `entries`. Which static that is (_preinit_warnoptions or _preinit_xoptions) stands only in a docstring. Law and state have no second list.
   - Wrong function: _PySys_ReadPreinitXOptions() with _preinit_warnoptions in both places (copy-paste of its twin). Its mirror is the same Lean term, so the law holds.
   - Input: PySys_AddWarnOption(L"error") and PySys_AddXOption(L"dev") before the start. CPython: warnoptions ["error"], xoptions ["dev"]. Wrong one: "dev" never gets to xoptions.
   - The English says "the texts of the first list" and "those of the second"; the Lean statement does not. Target fixes only where the texts go. In Sag/Wrong.lean "the other list" is the other target, not the other source. The difftest does look at the other list; the law does not.
   - Mend: both lists in the state (or a function Which -> List Wide); the law says which is read and cleared and that the other is unchanged; wrong functions that read, or clear, the other one. Syo already has keepWarn and keepX apart.
   - This is the verdict I am least sure of: if a docstring may say what an argument stands for, both are FAITHFUL.

## Missing limits and sentences, no change of verdict
- sysquick-lazy: a text is a List Char, so a str with a lone surrogate cannot be told. CPython gives the ValueError for '\udc80' (run), as the English says; name the limit or use codes as Sag does.
- sysquick-lazy: the text of the ValueError of the filter ("filter provided but is not callable") is not quoted.
- sysargv-argv: what path0 is, is outside (_PyPathConfig_ComputeSysPath0(), Python/pathconfig.c:352, row todo). One sentence would help, as the comment in the C source misleads: '-c' inserts '', '-m' the working directory, 'a/b.py' inserts 'a', a symlink the directory of its target (all run).
- sysargv-path and -argv: a code above 0x10FFFF is an ordinary way to the first fatal error (ValueError, run); the English only says "cannot be made".
- sysargv-argv: -P (safe_path) is not looked at by PySys_SetArgv(); only Py_IsolatedFlag is (run).
- sysquick-files cites Python/optimizer.c without lines; it is :2284-2289 for the build without the JIT.
- The thread state of _PyEval_IsGILEnabled() and interp of _Py_Executors_InvalidateAll() and _Py_ClearUnusedTLBC() are no arguments in World, only in its docstrings. There is one candidate only.

## The platform exclusions
None is compiled in an ordinary Linux release build. The tsv has 11 such rows, the nine new ones and two older ones; all were checked.
- MS_WINDOWS (#ifdef :1621 to :1823): _sys_getwindowsversion_from_kernel32, sys_getwindowsversion_impl, sys__enablelegacywindowsfsencoding_impl.
- USE_MALLOPT: sys_mdebug_impl. Neither configure.ac, pyconfig.h.in nor Include names the macro; the body would not compile (flag is declared twice).
- Py_REF_DEBUG: sys_gettotalrefcount_impl. Debug builds or an explicit option only.
- Py_STATS: the four sys._stats_* functions, --enable-pystats only.
- ANDROID_API_LEVEL: sys_getandroidapilevel_impl. __EMSCRIPTEN__ (:3879 to :4001): make_emscripten_info.
- hasattr(sys, ...) is False on the 3.15.2 build of pc for one name of each group.

## Possible CPython points, all small, nothing looked up in the tracker
- Doc/c-api/interp-lifecycle.rst:946-951 says that '' is prepended when argv[0] is no existing file; 'a/b' inserts 'a' (run).
- set_lazy_imports_filter(3) is a ValueError, where a TypeError is usual.
- sys._dump_tracelets(path) empties an existing file and then raises NotImplementedError in a build without the JIT (run).
- In today's main 27 of the 28 bodies are the same; PySys_SetArgv() reads tstate->interp->config.isolated there, and 0 without a thread state, in place of Py_IsolatedFlag.

## Not checked
No lake, lean or difftest run; the proofs were read for statements only. Read, not run: builds with the JIT, without the GIL or without pymalloc; lack of memory; the preinit functions; is_finalizing() giving True; a mode other than 0 and 1; argv with a NULL in it; Windows.
