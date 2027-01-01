# revWA: lazyobj-* (18), get_encoded_name (1): 18 FAITHFUL, 1 HOLLOW

## HOLLOW
_PyLazyImport_New (lazyobj-make). Input: `class P(str): pass`, then `z = __lazy_import__(P("pq"), globals())`.
- 3.15.2 gives <lazy_import 'pq'>: :41 is PyUnicode_Check(), and _PyImport_GetAbsName() hands the object on as it is.
- NewSays: `(∃ o, name = some (.other o)) → refuses`, for every World. But `.other o` with `textOf o = some t` is a str of a
  subclass: World.textOf says so, `same` and getattro use it so, and the difftest writes Str("a") as `.other "strsub"`.
  new_ then answers TypeError. The cases for `new` never have strsub as name, so the test does not see it.
- The English is right ("neither a str nor a lazy import"). One can say that such a name is to be written `.str`; no text says
  this, and a plain subclass of str is always in scope by AGENTS.md. This is the doubtful point of the verdict.
- Mend: refuse only when `textOf o = none`, and for `some t` let the root have the name t (the fromlist likewise); add the
  case to the difftest. Or write in the frame and at Obj that a str of a subclass as name or fromlist is `.str` with its text.

## Sentences to add or mend (no change of verdict)
1. lazyobj-names: for __lazy_import__(S("pq")) with a __repr__ in S, the second %R (and %R of the ImportCycleError) calls it:
   "... on unresolved lazy import MYREPR" (run). reprStr is a function of the text and cannot fail. Name the limit.
2. lazyobj-resolve: "after an import of the whole name by the import function of the interpreter the name is taken from the
   submodules that wait" is not so for the second import, after the first package was no package (:508 leaves name != lz_from, so :513 is false).
   The law is right. Input: nm.py that puts nm.x into sys.modules itself, `lazy import nm.x`. Say "when it was the first import".
3. lazyobj-resolve: "for a projection of a root with a tuple it is a new tuple": not for an empty tuple, which stays (:419-426).
4. lazyobj-resolve: "After a failure before this the exception gets its cause": not when the check of the recursion fails.
5. lazyobj-child: "makes a new root with its builtins and the first argument name" reads as the first part of the name; it is
   the whole argument `name`.
6. lazyobj-child: _PyLazyImport_Reify() also runs for an attribute of a module (Objects/moduleobject.c:1328, 1385), not only
   for a global name; and _PyEval_LazyImportFrom() also for `lazy import a.b as c`.
7. Lzo/Model.lean: the inner citations in resolve_impl are 7 to 14 lines off: walk_ :459-476, short_ :445-491, fetch_ from :494,
   second_ :519-531, done_ :533-561, import_ from :431, run_ from :414. Those of whole functions are right.

## The seldom paths, read in C and in the mirror
importerror, `__path__` contains (-1 gives NULL and a cause), dictitem and attr in the walk (cleared, so "not there"), the tail
(-1), and `__notes__` failing (e stays, no note): all agree. Run: ValueError from `__path__` in resolve, with its cause.

## Exclusions
traverse, clear, dealloc: true. They visit or drop the four references and free; no finalizer or weakref call is in them.

## Honesty of the test
The file is included whole; no stand-in hides a branch. Kind `real` has no code object and never the standard import function,
so causes, the shortened name and LoadChild run for real only in corelibs_lzo_check.py and here. Isolated: no re-entrance.

## CPython (today's main has the same file, byte for byte)
_PyLazyImport_LoadChild(), :606: `!PyDict_Contains()` takes -1 as true and gives the module with an exception set. Reproduced:
q/s/__init__.py deletes `__path__` and puts a key into globals() with hash("__path__") and an __eq__ that raises; after
`lazy import q.s.u`, `q.s` is SystemError "returned a result with an exception set". Needs an odd key: low priority.

## Not checked
Lean build, axioms, difftests: not run; proofs read by their statements only. Memory failures, threads, dict subclass as
namespace, KeyboardInterrupt in the walk, greenlets, free-threaded build: read only. The other rows of extload-info.
