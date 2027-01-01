# Review PB: Python/sysmodule.c sysinit-* (12 rows), Python/import.c impmod-* (22 rows): 34 FAITHFUL, 0 HOLLOW

## HOLLOW
None.

## Notes, no change of verdict
- impmod-get: "the frames of importlib are removed from the traceback" says more than remove_importlib_frames() does (import.c:3694-3755): all importlib chunks go only for an ImportError; for another exception only chunks that end in _call_with_frames_removed; with -v none. A KeyboardInterrupt in _lock_unlock_module() keeps its frames. The function is named, so a note: add "as this function does it".
- impmod-get, citation: _IMPORT_TIME_HEADER() is at import.c:134-141, not :131-138 (entry and Imd/Model.lean, done_).
- Sin/Model.lean, citations: SetIntItem/SetStrItem are at :3705-3708, not :3706-3709; SetFlagObj begins at :3591, not :3592; ENSURE_INFO_TYPE begins at :4086, not :4084; COPY_WSTR at :4177, not :4179.
- impmod-get: the importtime line shows the encoded name only to its first null character, and the width counts bytes. In the model (World.bytes), not in the English.
- impmod-lock: giving the lock back without holding it is a fatal error in _PyRecursiveMutex_Unlock() (Python/lock.c:431-437); _imp.release_lock() asks first. Only the callee; one sentence would help. ReInitLock sets the owner also when nobody holds the lock; its one caller holds it (posixmodule.c:799).
- impmod-dict, impmod-add: the RuntimeErrors get the exception that is being handled as __context__ (_PyErr_SetString()); World.error has only class and text, and the frame does not say so.
- impmod-add, impmod-remove: the modules are always an exact dict in a real process (run: sys.modules = other leaves PyImport_GetModuleDict() as it was), so the mapping branches are met only when C code swaps the field.
- sysinit-config: the law takes the dict as an argument, C reads interp->sysdict once at the start; only the docstring of the model ties the two. St has sysdict, so it could be a hypothesis.
- sysinit-core, sysinit-create: get_hash_info() is a parameter of the law; the English names it.
- sysinit-flags: the last four fields (gil and behind) are reached by name only, sys.flags has length 18. Not told.
- Some "wrong functions" change World and not the function (for example abiInfo_wrong4); still valid refutations, since the law holds for all worlds.

## Easy bodies (11)
_PyImport_AcquireLock, _ReleaseLock, _ReInitLock, _GetModules, _ClearModules, _InitModules, _ClearLazyModules, _SetModule, _SetModuleString, PyImport_GetModuleDict, _PySys_FiniTypes. The laws give the exact outcome and no other change of state.

## Checked by runs on 3.15.2
sys.flags for no option, -X dev, -P, -I, -X utf8=0, -OO -B -s -S -E -vv -bb -q -i, int_max_str_digits=0, warn_default_encoding, PYTHONHASHSEED 0/1/random; order of sys.__dict__; sys.implementation, abi_info, version_info, hexversion, api_version, _git, maxsize, maxunicode; pycache_prefix None and given, _xoptions, warnoptions, orig_argv; no instances of version_info and flags by a call, hash_info can be called. PyImport_GetModule(): None spec, _initializing true, value 5, int key, missing. PyImport_AddModuleObject(): int name, subclass of module. importtime=2: a lone surrogate and a name that is no str ('?'). Import lock: depth, release without holding, after fork.
The fields gil, thread_inherit_context, context_aware_warnings and lazy_imports do not show in repr(sys.flags); read by name they were 1 0 0 -1 without options and 1 1 1 1 with the three -X options.

## Possible CPython bugs
- _PyImport_InitLazyModules() gives the set with a MemoryError still set when PyDict_New() failed; _PySys_Create() goes on and fails later at an _PyErr_Occurred(). Harmless; today's main has the same lines (import.c:270-278). No other lead.

## Not checked
No lake, lean or difftest run; proofs and Wrong.lean were read in part only, not built. Read, not run: failures for lack of memory, fatal errors, NULL modules, another thread that waits, builds with Py_GIL_DISABLED, Py_DEBUG, __wasi__, big-endian, Windows.
