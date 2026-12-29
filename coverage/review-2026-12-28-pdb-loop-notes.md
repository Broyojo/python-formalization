# Review U: Lib/pdb.py, 43 rows (console, pyrepl input, __init__, async, loop, read, default, precmd, completion, commands, until, debug, interact, list, help, usage)
40 FAITHFUL, 3 HOLLOW (_read_code, _enable_multiline_input, _complete_expression)

## Limits that the English lacks
- pdb-old-locals: "The category of the two warnings, DeprecationWarning, is not in the proposition, only the text" (the harness drops category and stacklevel; on 3.15.2 both are DeprecationWarning).
- pdb-pyrepl-input: "gen_colors imports ColorSpan and Span of _pyrepl.utils first, for a blank text too; that this fails is outside."
- pdb-pyrepl-input: "What more_lines says is stated by itself; how multiline_input uses it is outside."
- pdb-read-code: "at the end of input print gets one line end and writes two" (print('\n')); with stdin one is written.
- pdb-read-code: if the row is mended by a limit: "leaving _enable_multiline_input raises no SyntaxError."
- pdb-loop: "getattr finds attributes of the class too; behind the with statement the old value is one of the object."
- pdb-init: "Tuples and lists are one thing in the model" (_chained_exceptions is a tuple, stack a list). The defaults are in the type Init, not in a conjunct.
- pdb-set-trace-async: the defaults of frame and commands are in the definition only; the law is for all values.

## Notes on verdicts
- _enable_multiline_input and _complete_expression: no wrong function passes, each law leaves one result. They are HOLLOW only by rule B, because a computed value of several steps is stated with the mirror's own expressions. Trimmed, FirstWord, NumberAt and FillAt in the same files show the form that is wanted.
- _read_code: only an exit of the manager that raises that very message shows the difference; the real manager calls readline.set_startup_hook() there. The statement admits it and the English says "whatever raises it".
- All 7 withdrawn rows are mended; each old wrong function is refuted in Lean now.

## Run on 3.15.2
_read_code with a manager that raises at its exit; default with a lambda, comprehensions, an error, SystemExit, '!'; do_help with 5 arguments and a topic that raises AttributeError; _complete_expression with 8 texts; completenames; the warnings; list, list 1,3, list 9, longlist, until, until 9, until x in a post mortem frame whose f_lineno is None; __defaults__ of Pdb.__init__.

## Not checked line by line
- Proof scripts; no build, no audit, no difftest. "Proven" is read from the registry and the theorems named.
- rstrip, strip, int, words, splitC, quoted, numE, str.splitlines: by name only. bdb set_until: its first lines only.
- PrecmdLaw, SourceLaw, FormatLaw, HelpLaw of pdb-usage, InvalidLaw, ContinueLaw: other rows.
- The wrong functions of ExecWrong and HelpWrong: by their comments; those of InputWrong: read. _pyrepl was not run on a terminal.

## Patterns
- Laws in the form On / Or / Get follow the body step by step; for orders of calls this is right, for computed values it is a copy unless the value is said in another way.
- The difftest replaces every outside call and computes no expected value with the source's expression; it is weak where an exception must come from one place with one text (see _read_code).
- Easy bodies (8): console __init__ and write, both curframe_locals, _create_recursive_debugger, complete_multiline_names, help_exec, help_pdb.
