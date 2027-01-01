# revUB: extload-info (6), extload-hooks (2), extload-result (4), extload-dlopen (1): 12 FAITHFUL, 1 HOLLOW

## HOLLOW
get_encoded_name (extload-info), by rule (B) of REVIEW_PROMPT.md; I found no input for which the Lean law is false.
- The body computes a text. The registered prop (Holding = Law fns, EncodedSays) has length, find, substring, encode and
  replace as calls into an arbitrary outside. Input: "pkg.my-mod"; the registered law alone does not say "my_mod".
- encoded_real (Idl/Wrong.lean) says it, but is in no prop, so Audit.lean does not look at it. The rule is that an
  unregistered theorem credits no row. Here the statement names it, not only the notes: this is the doubtful point.
- encoded_real is over List Char, and a Lean Char is never a surrogate. "For every str" is so too much: "a\udc80" is a str.
  (Real 3.15.2 gives Punycode b'a-l75g' for it; _info_init() fails one step later in PyUnicode_AsUTF8().)
- Mend: make the prop of extload-info `Law fns ∧ (the sentence of encoded_real)`, and write "for every str without surrogates".

## Sentences to add (no change of verdict)
1. extload-result: err of *p_res points to the _err of *p_res itself (importdl.c:526), not to the one of the local `res`.
   In the model err is a value, so a function without line 526 (pointer to a dead local) cannot be told. Name this limit.
2. _result_clear() and a success of _PyImport_RunModInitFunc() also make _err zero; not told (not visible while err is NULL).
3. extload-info: path and newcontext are borrowed (from filename or name, and from the UTF-8 of name); after _info_clear()
   they can point to memory that is free. "The other four fields stay" is right; say that they are not to be used.
4. extload-result: an object with an exception (kind 2), a raw definition (3) and a non-ASCII single-phase object (4) keep
   their reference for ever. The law has this; the English only says it by "in these two cases".
5. apply: __cause__ and __context__ are left to _PyErr_FormatFromCause(). Say that this is where they come from.
6. _Py_ext_module_loader_info_init_for_core() has no caller in 3.15.2 (grep in Python, Modules, Objects).
7. A name of more than 200 bytes is looked up cut, and the ImportError of the hooks has it whole. Both laws have it.
8. The pc run gives ValueError "embedded null character" for a name or origin with NUL; it comes from outside these bodies.
   The frame's "cut there" is right for these functions, not for _imp.create_dynamic().

## Honesty of the test
- Both C files are included whole. I saw no stand-in that hides a branch. Py_CLEAR is a macro of its own, same order.
- check() prints stderr when its assertions fail but never looks at the return code: a failure on the real interpreter does
  not fail the difftest. The try around create_builtin(N(name="\xe4")) has no else, so no exception passes too.

## Run on python3 3.15.2 (a.py here)
Names: "", "a.", 250 x, surrogates, NUL, '-', non-ASCII, a subclass of str, bytes, None. Origins: None, bytes, int, "", bare,
NUL, surrogates, 256 and 300 characters. _testmultiphase and _testsinglephase variants; a spec without name or origin;
create_builtin with a non-ASCII and an int name. All agree with the laws and the English as far as these calls show.

## CPython
Nothing to report. Main today has rewritten get_encoded_name() and _info_init() (name from spec, empty name and NUL refused,
"%T" in the TypeError) and has removed the three init_for_* / from_spec functions. _PyImport_FindSharedFuncptr(),
the hooks and the result functions are the same there. Small leak: an unknown kind in apply_error() loses err.exc; no kind is unknown.

## Not checked
Lean build, axioms and difftests were not run; of the proofs only the statements were read. Failures of memory, fstat()
failing, dlerror() NULL, a message that is no UTF-8, the seven init functions of check(), built-in modules: read only.
Windows, HP-UX and NetBSD variants: outside the build that the frame names.
