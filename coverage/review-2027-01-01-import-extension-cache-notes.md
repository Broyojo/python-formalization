# revTB: extcache-value (12 rows), extcache-table (13 rows) of Python/import.c: 24 FAITHFUL, 1 HOLLOW

## HOLLOW
_extensions_cache_clear_all (extcache-table): a false English sentence; the Lean law is right (u.locked = s.locked).
- "The others hold the mutex while they work, and it is free when they return." The others are the functions told after
  it: get, set, delete and clear_all. _extensions_cache_clear_all() (import.c:1600-1606) has no lock call, and its comment
  says "we don't need to worry about the lock". Input: every call, so each end of the runtime (_PyImport_Fini()).
- Mend: "_extensions_cache_get(), _set() and _delete() hold the mutex ..." and "_extensions_cache_clear_all() does not
  take the mutex". A wrong function that locks and does not unlock is already refused by the law.
## What the author asked about
- _find_cached_def(): true, data.def is never stored; today's main has the same text. The statement says that there has to
  be a table and that NULL is read from, which is what C does. It does not say "no caller". Callers: four PyState /
  modules-by-index functions through _get_module_index_from_def(), debug builds only; sys puts the table there early.
  I found no caller with a NULL table, by reading only.
- _extensions_cache_set() with a NULL key: the law pins it (found = false, memory for the entry, key = none -> r = none;
  no memory -> the failure). Only a demonstration in Ixc/Wrong.lean is missing.
  Lead, not developed: after a refused allocation of the key, C goes on and reads from a NULL key.
## Sentences to add (no change of verdict)
1. extensions_lock_release(): the law holds for every state, also for a mutex that is not held, where PyMutex_Unlock() is a
   fatal error (Python/lock.c:665-670). release_wrong2 is refuted on such a state (s0). Name it as a limit, and refute
   on a held state. Every caller holds the mutex.
2. get_core_module_dict(): sysdict_copy and builtins_copy are never NULL in the model. In C they are NULL early in the
   start and after interpreter_clear() (pystate.c:879-880), and Py_NewRef(NULL) crashes.
3. Mem.entry is one answer for the entry and for the room for more buckets. With a NULL key and only the second refused,
   C crashes in the hash first; the model gives the failure.
4. The assertions (m_index > 0, m_init and m_dict not both, def->m_init the same, m_copy NULL or m_dict given) are not
   told. The laws are those of a build with NDEBUG, while three rows exist only without it. Say so in the frame.
5. Notes of extcache-table: "import_find_extension() looks ... before the others": not for sys and builtins, where
   _PyImport_FixupBuiltin() asks the cache itself (import.c:2441-2445); and a key can still fail later for want of memory.
6. Two pairs can have one key ("a:b","c" and "a","b:c"). Model and test have it; the statement does not say it.
7. _set_module_index() (import.c:561-586) is merged into fixup_ without a citation.
## The three exclusions: all three reasons hold
- free_extensions_cache_value, hashtable_destroy_str: PyMem_RawFree() and nothing else.
- cleanup_old_cached_def: one Py_XDECREF(); AGENTS.md excludes dropped references. Wording: the dict belongs to an
  interpreter, not to "the runtime".
## Honesty of the test
The cut keeps whole functions; I saw no dropped line. Stand-ins: runtime, interpreter, UTF-8, dict copy with a refusal,
strlen() and destroy for NULL, no immortal marking. The room for the buckets is never refused, neither for a new table nor
for a rehash (here_table() refuses by size), so "memory is refused as the case says" is true but leaves these two out.
## Possible CPython bugs
- An extension in a directory whose name is no UTF-8 cannot be loaded: run, UnicodeEncodeError from the key. Known:
  gh-155247, closed; today's main has another key function.
- Lead, from reading only: a reference is dropped while the mutex is held; a finalizer that imports an extension would wait
  for it for ever.
## Not checked
Lean build, axioms and difftests were not run; proofs were read for statements only. Failures of memory, debug builds and
Py_GIL_DISABLED: read only. Only the script surr.py was run on python3 3.15.2.
