# Review revAG: Modules/_abc.c (22 rows) and the loop of Python/pythonrun.c (14 rows): 35 FAITHFUL, 1 HOLLOW

## HOLLOW: _abc__abc_register_impl (Modules/_abc.c:558, abccore-register)
- The Lean law is right: it has the call _PyType_SetFlagsRecursive(subclass, COLLECTION_FLAGS, flags of self).
- The English is false: "subclass and its subclasses get the flags of self and lose the other one of the two". set_flags_recursive()
  (Objects/typeobject.c:6531-6551) stops at a class with Py_TPFLAGS_IMMUTABLETYPE and at a class whose two bits are already those.
- Run on python3 3.15.2: with `class S(abc.ABC): __abc_tpflags__ = 32`, `S.register(int)` leaves int.__flags__ & 96 at 0, and
  `match 5: case [*_]` does not match. str and bytes, which collections.abc registers with Sequence, have 0 too; this is what keeps a str
  from being a sequence pattern. With X a sequence and its subclass Y registered with Mapping, a second Sequence.register(X) leaves Y at 64.
- Mend: one sentence ("an immutable class, as most built-in ones, keeps its flags, and so do its subclasses; when the class has these flags
  already, its subclasses are not visited"), and str or int, and the second registration, in flags() of corelibs_abq_check.py.

## Questions of the task
- _Py_SourceAsString: mended in model, law, shim (here_release tells the call), wrong functions 6 to 8, and the array and
  __release_buffer__ programs.
- The generator case that was removed (the type of an object that is no _abc_data): right. No Python object can claim that type:
  assigning __class__ is a layout TypeError and the type is no base type (both run). The wrong-type error still comes up: _abc_impl is
  OTHERS[0] in 1 of 41 answers, and the type of an _abc_data can change; the check program has it for issubclass and isinstance.
- The show_ref_count option is under Py_REF_DEBUG, which the frame leaves out by name.

## Six exclusions of _abc.c: all true
- abc_data_traverse, abc_data_clear, abc_data_dealloc, _abcmodule_traverse, _abcmodule_clear, _abcmodule_free only visit or drop references.

## Small notes, not HOLLOW
- runloop-any: "_PyRun_SimpleFile(), which closes the file itself" holds for a closeit that is not 0, and not when `__main__`, the loader or
  the arena fails; runsrc-main says so.
- runloop-one: PyUnicode_Splitlines() also splits at form feed, \x0b, \x1c and so on, where the parser counts no line, so text can be another
  line there; the law has the call, and the English does not say it.
- abccore-init: a name in a base's __abstractmethods__ that is no str is the TypeError of the attribute lookup; only "each failure" covers it.
- abccore-state: here_typestate() of the shim does not look at the type it is given; _PyType_GetDict() is the identity. Neither is named.
- A few line ranges in comments of Abq/Model.lean are one to four lines off (direct :385-414, names :442-468).

## Possible CPython bugs
- None found in these functions.

## Not checked
- No build, audit or difftest was run; proofs were skimmed, and the refutations read by their heads.
- A terminal of the system, free-threaded and debug builds, memory failures, the real parser's error codes.
