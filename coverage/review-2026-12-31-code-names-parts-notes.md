# Review JA: Objects/codeobject.c (Cln, Cin, Cwx, Ckc), 30 rows: 30 FAITHFUL, 0 HOLLOW

## Findings of the last review, looked at again
- :41 notify_code_watchers: the format, the name and the code object are arguments of `unraisable` in `told`, and a wrong function with another text is refuted. Mended.
- :3255 _PyCode_Init has an entry now (codewatch-init-fini), with _PyCode_Fini. Mended.
- The three limits (exact type checks of the keys, lone surrogates in repr, PyCode_AddWatcher(NULL)) are in the entries. Mended.

## Small things, no verdict changed
- :147 the note cites #ifdef lines 140-179; the #ifdef is line 139 (139-179).
- codewatch-init-fini cites Python/initconfig.c for _PyStatus_OK(); the macro is in Include/internal/pycore_initconfig.h:23.
- codeparts-copy-names: "the name of the type" is tp_name (the model says so). For a static type it has the module:
  `types.CodeType(..., names=(datetime.date.today(),), ...)` says 'datetime.date', while __name__ is 'date'. Write tp_name.
- codeparts-should-intern: a text here is of Unicode characters, so a lone surrogate (answer 0, as for all that is not ASCII) is outside; not named.
- codenames-kinds: kind is a natural number in the model and an unsigned char in C; not named. All kinds in use fit.
- codenames-cached: the counts fit the names unless a free name is local or cell too. The compiler and code() never make such kinds;
  marshal data made by hand can. The notes of codenames-kinds say who makes good kinds, the frame does not name marshal.
- codenames-oparg: 2**31 (OverflowError), 2.5, None and 'a' (TypeError) fail in the clinic code; named as outside of the function.
- codeparts-validate says firstlineno and nlocals are not looked at; struct _PyCodeConstructor has no nlocals.

## Run on 3.15.2 (pc)
Names of a function with each sort of argument, cells among them; a comprehension at module level and in a class body; the same tuple twice;
_varname_from_oparg with 12 arguments; co_names with an int and a subclass of str through code() and replace(); the TypeError with long ASCII and
non-ASCII names of types; the errors of _PyCode_Validate that code() can reach; repr with line 0, a quote and a line end in the file name;
9 watchers, five bad IDs, a failing watcher with both events.

## Possible CPython bugs
- None new. Leads, not developed: argcount and kwonlyargcount near 2**31 together pass the last check of _PyCode_Validate because the C int wraps
  (the entry says so); kinds from marshal that are free and local at once would make get_localsplus_names() write behind its tuple;
  a watcher that clears a later place leads to a call of NULL (known).
- _PyCode_Validate, notify_code_watchers, get_localsplus_names, get_localsplus_counts and validate_and_copy_tuple are the same on today's main.

## Not checked
Lean was not built and no difftest was run. The proofs were only searched for sorry, axioms and the like (none) and read in part for Cin; the laws, models
and wrong functions of Cln and Cin were read whole, for Cwx and Ckc the models and laws. Memory failures, NULL parts, more than 2**31-1 bytes of code and an
odd address of the code were judged by reading. Rows codecount-*, codebytes-*, codekey-compare, codekey-hash, codewatch-extra and
codewatch-sizeof are not judged here.
