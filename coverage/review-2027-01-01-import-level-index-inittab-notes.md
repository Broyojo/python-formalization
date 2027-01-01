# revRB: impframes-*, implevel-*, modindex-*, inittab-* of Python/import.c (22 rows): 20 FAITHFUL, 2 HOLLOW

## HOLLOW
PyImport_ExtendInittab, PyImport_AppendInittab (inittab-table). The same gap in both, and a judgement call:
the law of each single call is true, but it does not separate a borrowed name from a copied one.
- Imt/Model.lean: Entry.name is the text (Bytes). In C it is a `const char *` that is stored as it is (memcpy of the
  struct, import.c:2673-2675, 2694). A function that copies the names (strdup) satisfies every law.
- Input (program in C, libpython 3.15.2, before Py_Initialize(); c.sh here):
  char buf[9] = "mod0"; PyImport_AppendInittab(buf, one); strcpy(buf, "mod1"); PyImport_AppendInittab(buf, NULL);
  The last two names of PyImport_Inittab are then "mod1", "mod1", and sys.builtin_module_names has mod1 twice.
  A function that copies gives "mod0", "mod1". A name from a temporary string is the same case.
- Why not only a note: AGENTS.md asks to say when a thing is taken over without a copy; names made at run time are
  plausible in an embedding program; neither the statement nor its frame has a word on it, and the docs are silent.
- Mend: make the name of an entry a pointer with its text in the state (or a pair of pointer and text), let the law say
  that the pointer is kept, add the wrong function that copies, and one sentence: "the strings of the names are not
  copied; they must stay as they are as long as the table is used". init_builtin_modules_table() shares them too.

## Missing sentences (no HOLLOW)
1. implevel-object: level_det also uses Strs (the absolute name is a str); the statement names only Cuts. For an absolute
   name that is no str the law is silent for a level above 0. Real: always a str.
2. implevel-object: for a level above 0 None in sys.modules under the cut name is the result, None, without an error
   (python3: sys.modules["pp.a"] = None, name "a.b", package "pp", level 1). The statement is right, but easy to misread.
3. implevel-load: the probes of DTrace get PyUnicode_AsUTF8(abs_name), not abs_name; for a lone surrogate that is NULL with
   an exception set when importlib is called. Only with DTrace.
4. modindex-state: PyState_AddModule() for a definition with the index 0 (no PyModuleDef_Init()) gives 0 and stores the
   module at 0, where PyState_FindModule() never finds it. It follows from the two entries; a sentence would help.
5. modindex-state: NULL as module is not told (Py_NewRef(NULL)).

## Honesty of the tests
The Difftest texts say what is a stand-in, and that is what the files do: imr real only, iml both, imx and imt cut text
with real calls at the start.

## Run against python3 3.15.2 (a.py, b.py, c.sh here), all as the entries say
- ImportModuleLevelObject by ctypes, 28 groups of inputs, and e1..e4: chunks of importlib trimmed or kept, with and
  without -v; refused audit hook; sys.meta_path, path_hooks, path missing; -X importtime and importtime=2.
- 'import' audit event: five arguments, raised in Python (_bootstrap.py:1330), not in these C functions, as the entry says.
- PyState_*: index 0, -1, beyond the list, twice, slots, _PyState_AddModule. Inittab: empty, twice, NULL, second start.

## Possible CPython bugs
None worth a report. Item 4 above is a silent success; the two functions are the same in main today (see the hash check).

## Not checked
Lean build, axioms, difftests not run. Fatal errors of PyState_* and Inittab after the start, failures of memory, DTrace,
_PyImport_ClearModulesByIndex() and _modules_by_index_set() on their own: read only. Free threading: read only.
My scripts made temporary directories under /tmp on pc (tempfile, mktemp -d), against the brief; they are removed.
