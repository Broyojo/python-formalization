# revV: Lib/pdb.py, 58 rows (12 HOLLOW, 46 FAITHFUL)

## Patterns
- Defaults (8 rows): `Law (fun a b => f a b)` fills in every argument, so the Lean default is never used. One conjunct per function for the short call mends each.
- Handled exception (2 rows): `self._error_exc` and `sys.exception` are calls without the exception; what the function itself raises (SyntaxError) is in neither log nor state.
- The same hole is in `Pdb.default`, `do_debug` and `_set_trace_async` where they call `_error_exc` (Exec.lean, ReadLaw.lean); those rows are the other reviewer's.
- Bytes (1 row): `bytesV []` is a cons and so true; b'' is false in Python.

## Limits that the English lacks
- all nine entries: "An object known by identity only is true, and equal to itself only; an object whose __bool__ or __len__ says otherwise is left out." (V.truth, Out.lean)
- pdb-server-input: "begidx is an int or a bool when it is compared with 0." (_complete_any with 0.0 calls completenames in CPython.)
- pdb-server-wire: "That listener and stop_thread use the event and the thread made here is not said: their laws hold for any event and thread." (ListenerAt drops the event.)
- pdb-server-run: "Python runs without -O." (the assert of _run_in_python_repl)
- pdb-server-run: "The object has curframe." (StartAt names the class 'Pdb' in the AttributeError of a _PdbServer without it; __init__ always sets it.)
- pdb-trace-functions: the text of the AttributeError without Pdb._last_pdb_instance is wrong; correct it or say that the attribute is there.

## Difftest
- SockFile.readline gives an object, '' or None, never b''.
- op_serverDefault and op_runInRepl do not record sys.exception() at the call of _error_exc.
- op_modRun, op_modRuneval, op_modPostMortem and op_serverInit do vary the number of arguments; set_trace writes None for an argument left out before the model sees it.
- No generator computes an input with the source's own expression, as far as read.

## Not checked line by line
- Proofs (x_iff, fin_loop, main_proven): read as statements only; no build was run.
- UnicodeObj.unicodeRepr behind `quoted` (_ScriptTarget.code), taken as reviewed elsewhere.
- Wrong-function proofs: names, comments and most right-hand sides, not each `decide`.
- argparse, runpy, json, codeop, threading are the outside here.

## Run on 3.15.2
b'' in _read_reply (EOFError, nothing sent); 'if x:' in default and _run_in_python_repl (SyntaxError: Incomplete command); begidx 0.0; a tuple in completions (refused); signatures; set_trace without the class attribute; do_interact without a frame.
