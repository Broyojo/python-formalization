# Lib/pdb.py, 68 rows (bp_commands is in, because it shares pdb-onecmd; find_function, lookupmodule, defaultFile and the breakpoint rows are out)
## Main defect: a frame whose f_lineno is None
- Common source: after `except*` that does not match, or raises, the frame has f_lineno None. In post_mortem `list`, `list .`, `until`, `until 3` are a TypeError out of the debugger; `longlist` has no '->', only '>>'.
- Env.noLine exists and user_line uses it, but do_until, do_list and _print_lines read (fr f).line, an Int, whatever noLine says. The harnesses (pdbrun, pdbshow) make only int lines there.
- The TypeError of list and until looks like a CPython defect of its own (not searched for duplicates).
- Stepping through `except*` with `n` ended in a TypeError of bdb.stop_here (f_lineno >= stoplineno): belongs to the bdb rows.
## Limits to add to the English
- pdb-go, pdb-list: "f_lineno of a frame is an int; CPython can give None" (only if the TypeErrors are not modelled).
- pdb-setup, pdb-interaction: "the stack is that of bdb-stack, where the line of a frame is an int".
- pdb-stack, pdb-list, pdb-jump, pdb-go: "exceptions are compared by the name of the class; a subclass of KeyboardInterrupt or ValueError is not caught in the model". CPython catches it.
- pdb-stack: "a KeyboardInterrupt comes from the repr, not from writing"; pdb-list has such a sentence.
- pdb-setup: "a task is true" (the source asks `if self._current_task`).
- pdb-precmd: "one line" is said; pyrepl can give more, and then the columns belong to other lines.
## Harness changes that were asked about
- Aliases stop at the ninth use, the model has n = 8: at most 5 aliases and short lines, so nothing that ends is cut; the law is for every n.
- "set_trace always has a caller": true in CPython, for sigint_handler(frame=None) it is the handler's own frame, as in the model.
- AssertionError: only the one with pdb's text is accepted in pdbchain; pdbrun accepts any and compares it. Hides nothing.
- `__return__` from the state: only for do_exceptions in pdbchain; what the model is given is what user_return wrote. Hides nothing.
- What does hide something: f_lineno None is only set for the "user" cases, never for list, until, longlist.
## Patterns
- Nearly all laws have an `_only` theorem, so the question is whether the model is right, not whether a wrong function passes.
- Specification that is the mirror's own function: `pieces` in VarsLaw. Near to it: Fills and Expands (precmd), tbDict and rcKeeps (setup); accepted, as they are relations or one expression.
- StatusLaw, EofLaw, KeptLaw are rfl over the calls; accepted as an order of steps.
- The recorded bugs (jump to a blank line, list below 1, TokenError in source, empty alias, equal exceptions) are said in the proven entries as CPython does them. I ran jump, list -5,2 and -3,-1 ('>>' at -1), the empty alias and the equal cause; not the TokenError.
## Not checked line by line
- The proofs, Bd/* laws (set_until, set_continue, get_stack, format_stack_entry), Shlex, str helpers (int, splitlines, repr, lower), the wrong functions beyond a look.
- No difftest and no Lean was run; pyrepl, colors and the monitoring backend were not tried.
