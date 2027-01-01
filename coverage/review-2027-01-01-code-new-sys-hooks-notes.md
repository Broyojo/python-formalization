# Review of Cmk, Cnw, Cdl, Ccd, Cin, Sya, Syh, branch next39land: 32 rows, 25 FAITHFUL, 7 HOLLOW

## HOLLOW (all inputs run on 3.15.2)
1. codeobject.c 769 PyUnstable_Code_NewWithPosOnlyArgs (codenew-positional) and 2756 code_replace_impl (codenew-replace).
   Input: `def f(x): g = lambda: x; return x in {1, 2}`, then `f.__code__.replace(co_varnames=(1, 'g'))`: TypeError "Can't compare int and str". Without the frozenset it is the SystemError.
   PyUnicode_Compare(1, 'x') sets the TypeError and the loop goes on (codeobject.c:812-820); intern_constants() calls PySequence_Tuple() for the frozenset, and this takes the exception that is set for
   one of its iterator (abstract.c:2033). World.same has no state, and its comment says that the TypeError "is replaced by a later one".
   Mend: let the comparison leave the exception in the state (or a flag that World.new gets), say in both statements which error comes, test non-str names with cells and a frozenset constant.
2. codeobject.c 2288 code_new_impl (codenew-constructor). Input: CodeType(..., firstlineno=-1, ...) gives co_firstlineno -1.
   The statement says that a negative "stacksize, flags or firstlineno" is found by _PyCode_Validate(). Mend: take firstlineno out and say that it is not checked (codeparts-validate says so already).
3. codeobject.c 310 validate_and_copy_tuple (codeparts-copy-names). Input: names=(1,) gives "not 'int'", (None,) "not 'NoneType'".
   "for a static type it has the module, as in datetime.date" is false for the types of builtins. Mend: "for a static type outside builtins". Types made by PyType_FromSpec (re.Pattern) have the module too.
4. sysmodule.c 80 PySys_GetAttr (sysattr-get), 118 PySys_GetOptionalAttr (sysattr-optional). Input: PySys_GetAttr(1), (None), (b'x'): 'int', 'NoneType', 'bytes'.
   "%T, the full name of a type with its module" is false there. Mend: "without the module for builtins and __main__" (typeobject.c:1694-1724). Law right; the mildest of the seven.
5. sysmodule.c 586 sys_breakpointhook (syshook-breakpoint). Input: PYTHONBREAKPOINT=0 with `python3 -E` or `-I`: pdb.set_trace is called, not None.
   Py_GETENV() is NULL when the environment is ignored. Mend: say it in the statement, let World.getenv stand for Py_GETENV() with the flag, test it with -E.

## Notes only
- codemake-*: "_PyCode_Quicken() writes counters when it is told to": it writes other counters when it is not told to, and it changes the argument of GET_ITER by the flags (specialize.c:47-113).
- codemake-init, notes: co_executors is set to NULL without any #ifdef (codeobject.c:565), not "only with a second tier".
- codenew-replace: a name of a subclass of str gives the SystemError too, where types.CodeType() copies it; one sentence would help.
- codenew-*: the frame names ValueError and SystemError of _PyCode_Validate(), not its OverflowError.
- codebytes-only-none: with executors, a number behind the end of their array is not named (second tier only).
- syshook-display: PyFile_WriteObject() looks up `write` before it calls repr(); the notes of the entry could say so.

## Possible CPython bugs (main, read today, has the same code for the first three)
- Item 1: the wrong exception comes out, and assert(!PyErr_Occurred()) fails in a debug build.
- LOAD_FAST_AND_CLEAR with a negative oparg in the hidden-locals loop can touch memory in front of the kinds; not run, not developed.
- sys_displayhook_unencodable() goes on with a NULL escaped_str after a failed decode; not run, not developed.
- CodeType(argcount=2**31-1, kwonlyargcount=2**31-1) passes "co_varnames is too small" since the C int wraps (run on 3.15.2; the entry says so).

## Not checked
- No Lean, lake or difftest was run; proofs were only searched for sorry, axiom and native_decide (none). The shims were not read, and the difftests only by search.
- Watchers, free functions of co_extra, failing allocations and PyCode_NewEmpty() were judged from the source, not run.
- _PyCode_ReturnsOnlyNone() was not called; that the counter is 253 after 192 calls is taken from the last review.
- Free-threaded, debug and second-tier builds. The Argument Clinic wrappers are outside the rows.
