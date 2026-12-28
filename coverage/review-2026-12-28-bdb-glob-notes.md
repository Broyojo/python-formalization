# Review notes: bdb, pathlib Path.glob, zipfile glob

Limits that the English lacks (entry id: sentence to add)
- bdb-set-break, bdb-clear, bdb-breakpoint, bdb-stack: "Line numbers, breakpoint numbers and ignore counts have at most 4300 digits; beyond that the text cannot be made, and ValueError 'Exceeds the limit (4300 digits)...' comes (clear_bpbynumber gives that text)." Better: mirror it. Seven rows are HOLLOW for this alone.
- bdb-run: "runcall calls func with just the args and kwds given" (to be stated, not only written); "a text is compiled as '<string>' in mode exec; that is part of the program here".
- bdb-commands, bdb-events, bdb-stack: "f_lineno of a frame is an int; CPython can give None."
- bdb-commands, bdb-events: "for a Bdb after reset; before it stopframe, botframe and the like do not exist (AttributeError)." Only bdb-run says it.
- bdb-set-break: "_load_breaks: the order of the files and lines is not said." "The working directory exists (else getcwd raises)."
- bdb-stack: "The frame's globals are not used to find the source (__loader__)."

Real sessions (3.15.2, one Bdb subclass with random commands, 300 programs on each backend, 56631 checks)
- Nested calls, a generator, yield from, an exception, a comprehension; step, next, until, return, stepinstr, continue, quit; temporary, conditional (true, false, raising), ignored, disabled breakpoints, one by function name; skip. Each event was compared with LineLaw, CallLaw, ReturnLaw, ExcLaw, OpcodeLaw, TraceLaw, each command with CommandLaw, ContinueLaw. No difference on either backend.
- On a line with a breakpoint the outcome was only checked in part: "no hit, no stop", not which breakpoint counts.
- The user calls of the two backends differ in 15 of 300 programs; the three looked at have opcode events. The entries promise nothing on this.
- monitoring as logged calls is enough for restart_events and disable_current_event, not for start_trace and stop_trace, whose only content is the branch. Leaving out update_local_events in _set_trace_opcodes made no difference in the two sessions tried.

Difftest of bdb: fake frames, sys.settrace, _getframe and tracer. Not checked by it: start_trace/stop_trace per backend (the stub's start_trace is the fake settrace), update_local_events, the order in which the interpreter sends events, f_lineno None.

One Bdb only (Own), Posix without case folding, and tables shared by the class are written limits.

pathlib: 11789 random calls on one real tree against a Python copy of `gives`; no difference (few kinds of sets, no circles of links, no pattern with two '..').
zipfile: 45795 random patterns inside SetsOk against a Python copy of the specification; no difference. Outside SetsOk ([], [^], a slash, line feed or backslash in a set) 3141 of 14205 differ from that copy; the notes of the entries exclude them. The PatternError text is said only up to 'bad character range', and that is written.

Not checked line by line: the proofs; the wrong functions beyond their headers; Zg/Body.lean, Zg/Law.lean, Zg/Text.lean and the model behind pl-iterate and zp-lib (reviewed before); normpathC; the lexer `tokens` of fnmatch; the case tables.

Pattern: the laws are good specifications with an own conjunct for each function; the failures are integers printed without the digit limit, a two-way branch folded into one Bool, and a call without its arguments.
