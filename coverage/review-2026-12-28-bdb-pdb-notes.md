# Review notes: bdb and pdb (branch next8land)

Limits that the English lacks (entry id: sentence to add)
- pdb-find-function: "The entries of linecache are complete lines, each with its line end" is NOT enough as a limit when the cache of timeit is to count; better mirror ''.join and io.StringIO. The notes call "what linecache has" given, not its form.
- pdb-find-function: the statement says that the answer is the name, the file and the line; the proposition has the line only (said in the notes). Move the limit into the statement, or put both into Ans.
- pdb-find-function: "compile is called with the file name and 'exec'": comp takes the text only.
- bdb-tracer-switch: "update_local_events without a frame begins at its caller" (to be stated, not only written). The limit on the local events between the steps of the walk is written.
- bdb-tracer-switch: "The tracer's id is 0 and its name bdbtracer" is built into the model; no law says that __init__ sets them.
- bdb-demo: "the debugger of test is any Bdb" is what the law says at present.
- bdb-tracer-events: that each wrapper gets its own event is said by the definition fire, which no law uses.

Real runs (3.15.2, pc)
- start_trace: get_tool, use_tool_id, eleven register_callback (each with its own callback), get_tool, set_local_events, set_events, in this order; stop_trace: get_tool, clear_tool_id, free_tool_id. Id 0 everywhere. As the model, but the kind of callback is not in it.
- update_local_events() without argument sets the events of the caller's code; `update n none` of the model does nothing.
- One program of my own (generator, caught exceptions, loop on one line) with Bdb on both backends: the same 38 user calls.
- A foreign tool: ValueError, function and thread kept, the tool left alone by stop_trace; Bdb.run ends with that ValueError.
- An exception of a trace function: it goes on, the id is free, f_trace is None. Another thread: no event. DISABLE: no event in the second call, all again after restart_events.
- The digit limit: set_break, clear_bpbynumber, format_stack_entry, bpformat and __str__ as the laws say.
- find_function: latin-1 file, CRLF, 'async  def  f (x)', 'a.b' against 'aXb', a directory, no file, a bad coding line, bad bytes, a generic function: as the laws say. Cache entries without line ends: not (see verdicts).
- foo on an object of my own: * with 10, / with 2.

Not checked line by line: the proofs; the wrong functions of Bd/Wrong.lean and Bd/StepWrong.lean; PruneLaw, setContinue and the invariants Own and Cls (reviewed before); intOfStr; runMon and runT beyond a reading; f_lineno None (rare, written).

Patterns
- What the body itself computes or names is a parameter or a constant of the model: mul10, half, the class Tdb, the callback of an event, the id and name of the tool.
- A Python assert in the difftest (callback names, the triple of an exception) stands for what the law should say.
- The input of the model is computed with the source's own expression (the joined cache).
