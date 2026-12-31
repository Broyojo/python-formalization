# Review of Frm (frame object), Mdf (module definition) and _PyGen_ClearFrame, branch next36land

## HOLLOW
1. Objects/genobject.c 178 _PyGen_ClearFrame (gen-clear-frame-outcomes). "created: ... then the frame's contents are dropped" is false for each call of
   frame.clear(), the only caller (frameobject.c:2011).
   Input: `def g(x): yield x`, `gen = g([1]); f = gen.gi_frame; f.clear(); f.f_locals` gives `{'x': [1]}`. A coroutine does the same after its warning.
   Cause: _PyFrame_ClearExceptCode() goes to take_ownership() when the frame object is not uniquely referenced.
   The Lean world has only `stackTop` for "contents", so the law cannot show where the variables go.
   Mend: give the generator its variables and an "object referenced elsewhere" flag; two cases (moved to the frame object / dropped); correct the English.
   The rows gen_clear_frame (167) and gen_close (464) rest on the same function: after `f = gen.gi_frame; gen.close()` f.f_locals keeps the argument too.
   They say "cleared" and "drops the frame's stack". I did not judge them.
2. Objects/frameobject.c 2302 PyFrame_GetVar and 2336 PyFrame_GetVarString (frameobj-getvar): the English only, the Lean law is right (names = co_localsplusnames).
   Input: a module with `modvar = 7`, `PyFrame_GetVar(sys._getframe(), 'modvar')` is NameError "variable 'modvar' does not exist"; `q = 5` in a class body too.
   The statement says "the first variable whose name has the text of name decides, and the answer is its value" and names only the free variable of a class body.
   Mend: one sentence: only the places of co_localsplusnames are searched; ordinary variables of a module or class body, which stand in f_locals, are the NameError.
   This is a strict reading; whoever takes "variable" as "place of co_localsplusnames" would pass both rows.

## Missing limits and sentences (notes only)
- mobjdef-clear: PySys_WriteStderr() cuts the verbose line at 1000 bytes and adds "... truncated"; a key with a NUL ends there. Not said.
- mobjdef-fields: that GetState() gives the module's own memory, not a copy, stands in the notes only; it belongs in the frame.
- mobjdef-exec: Python/slots.c can warn or refuse for NULL and duplicate slots; covered by "an input", but only an invalid slot is named.
- frameobj-new: tstate is not looked at (default build); not said.
- frameobj-clear: the effect for a generator not started is opaque in the law and rests on frameobj-clear-empties and on row 1 above, which is HOLLOW.
- frameobj-getvar: _PyFrame_Initialize() starts at code unit 0, so the branch of frame_init_get_vars() (lasti < 0) seems not to be reached on 3.15.2; could be said.
- frameobj-getvar: the assertion that a free variable's place holds a cell can fail for PyFrame_New() with code that has free variables; possible crash, not developed.

## Bug record corelibs-frame-clear-unstarted-generator
- True: reproduced on 3.15.2 (generator and coroutine). A second clear() empties the frame.
- A bug by Doc/reference/datamodel.rst ("clears all references to local variables held by the frame"); low priority is right. No test in Lib/test/test_frame.py covers it.
- New as far as the search shows: 12 searches with unquoted words through search/issues, 8 with exact phrases (empty). Nearest: 111792 (suspended frames), 143112 and 142995 (free threading),
  141112 (reference cycle of exhausted generators), 62134 (the original feature), 164635 (open, free threading, deferred locals). None reports this.
- main, read today: frame_clear_impl(), gen_clear_frame() and _PyFrame_ClearExceptCode() have the same path. Not run on main.
- 143112 and 142995 are worth adding to the record: they changed the same functions.

## Other CPython
- "cannot clear an suspended frame" (grammar) is still in main.

## Not checked
- No Lean, lake or difftest was run; the proofs were not replayed, only searched for sorry, axiom and native_decide (none).
- explain_incompatible_stack(): texts compared with the source, no jump was run. The setter of f_lineno and mark_stacks are earlier rows.
- Mdf was judged from the source only, no C API call was run. The shims were not read; of difftest/corelibs_frm.py only a few lines.
- The excluded proxy rows (dealloc, tp_clear, visit) have no line in verdicts.tsv, as the other reviewer has the proxy; their exclusions look right by AGENTS.md.
