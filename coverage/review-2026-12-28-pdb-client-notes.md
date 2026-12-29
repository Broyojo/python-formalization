# revY: Lib/pdb.py, 34 rows: 34 FAITHFUL, 0 HOLLOW

## The four rows that count already: still right
- _PdbInteractiveConsole.__init__ (pdb-console): MadeArgs fixes None for ns and message left out; body as before.
- Pdb.__init__ (pdb-init): InitArgs with GivenAre fixes all nine defaults (:499-500); InitAt unchanged; identchars run on 3.15.2.
- _ModuleTarget.__init__, _ZipTarget.__init__ (pdb-module-target): print_exc now stands with the handled exception; ImportError branch, order and sys.path unchanged.

## Limits that the English lacks (none makes a row HOLLOW)
- pdb-attach: "Tuples and lists are one thing in the model": the addresses (host, port) and ('localhost', 0) are tuples; create_server refuses a list.
- pdb-attach: "getsockname and accept give pairs" (true for the IPv4 socket that create_server makes).
- pdb-client-wire, pdb-client-input, pdb-client-loop: "A SIGINT comes only within a call of the outside; one between two steps of a body is not modelled."
- pdb-client-loop: "socketpair gives a pair."
- pdb-client-loop, pdb-server-input: "A line that is no UTF-8 is a UnicodeDecodeError, which goes on" (the English says that a line that is no JSON is printed or told; the statement is right, JSONDecodeError only).
- pdb-client-input: "format_exception_only gives a list of texts."
- pdb-server-run: "The compiler leaves _interact_state a dict" (None there is a TypeError that CPython tells; the model marks it as another shape).

## Run on 3.15.2 (outside replaced, no process attached)
process_payload with 14 values; _ensure_valid_message with 9 dicts; complete with 16 JSON values, 4 states, b'', no JSON, no UTF-8, within a block; _readline over socket pairs (two lines at once, EOF with a partial line, waiting SIGINT); read_command with 12 inputs in 3 states; _sigint_handler with real signals (handler, wakeup number, sockets behind an exception); attach on linux, win32 and with a PermissionError; _connect three ways; six signatures. All agree with the statements; the floats among them are outside by the written limit.

## Not checked line by line
- Proof scripts; no build, audit or difftest was run. "Proven" is read from the entries and coverage/registry.tsv.
- strSplitlines, isSpace, Bd.strip: by name and use only. merged and MergeLaw, _exec_in_closure, _exec_await: other rows, read once.
- Wrong functions in AttachWrong: all read, not each `decide`. In the other files: those new on this branch, by comment and right-hand side.
- The difftest: the diff of this branch read as text; no expected value is computed with the source's own expression.

## Patterns
- Each law leaves one result (x_iff), so a wrong function can pass only where the frame joins two values: tuple and list, objects by identity, a method by its name ('handler', 'complete').
- Texts of a fixed template (Script, the version text) stand in the statement as in the mirror; the template is the only specification there is. The difftest runs the real textwrap.dedent, and the text written by 3.15.2 was compared here.
- _read_code says rstrip('\r\n') with the mirror's expression; one library call, accepted as by the last review.
- Easy bodies (7): _ScriptTarget.filename, run, runeval, post_mortem, _PdbServer.message, _PdbClient.__init__, send_interrupt.
