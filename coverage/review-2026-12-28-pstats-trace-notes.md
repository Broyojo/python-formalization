# Review of pstats, trace, subprocess._execute_child, calendar.main (branch mend8land)

## Limits that the English lacks (entry: sentence to add)
- trace-names: "Modules and directories are texts or items that have no hash or are no path: a hashable item of another type (an int) as a module is not considered."
- trace-main: "That the file is both infile and outfile, of CoverageResults and of Trace, is asserted by the test." The model passes one text for both, but the statement says "twice".
- trace-write: "makedirs gets exist_ok=True, asserted by the test" (row marked HOLLOW until this is stated or modelled).
- trace-results: "the functions and callers are copies" is not in the proposition (row marked HOLLOW).
- trace-results: "Trace.results: that the functions and callers of the tracer do not change rests on these copies."
- trace-sources: the order of the keys of _find_strings and _find_executable_linenos is not said.
- pstats-sort, pstats-reports, pstats-add: "Each method returns the object itself, asserted by the test" (pstats-object says it).
- pstats-browser: "The times are no NaN" (do_sort uses the sort of any table).
- pstats-browser: the link of do_stats, do_callees and do_callers to their report is a constructor chosen in the handler, not a conjunct with the method's name.
- pstats-load: what an object holds after a failed direct call of init() is not said.

## Checked with the interpreter (3.15.2)
- calendar.main: -m -99999999999999999999, -999999999999999999, the boundary -354745078340568300 (text) and ...301 (OverflowError), -5, a wide positive -m with negative -w and -s, a month and html with a very negative -m.
- Popen(umask=-1.0, 1.0, -0.5, None, 'x', False, -1); int(_, 16) of bytearrays over 200 bytes with quotes on both sides of byte 200.
- CoverageResults: calledfuncs and callers are new objects.
- All other verdicts are from reading only. No Lean, audit or difftest was run by me.

## Not checked line by line
- Proof terms anywhere; that the entries' theorems compile is left to the build gate.
- TraceMod/SourceWrong.lean, Diff.lean, HookDiff.lean; difftest/corelibs_trace.py, corelibs_pstats_load.py, corelibs_subprocess_exec.py, calendar_main_diff.py (searched, not read).
- SubprocMod/ExecWrong.lean: only its changes were read.
- The argparse model below trace-main and calstat-calendar-main-cmd, and the rest of CalCmd.lean, which only changed for the wide page.
- subprocess-start's statement on steps (unchanged, reviewed before).

## Patterns
- Both HOLLOW rows lose something in the shape of an outside call or an object's identity; the difftest asserts it but the entry does not say so.
- Shared helpers in model and law: `expand` (expandtabs), `fix2`/`since` ('%.2f'), `hexInt`, `reprB`, `decode`. They are pinned by the difftest only.
- trace.main: common command lines have several options (`--count -C . prog`); TableLaw is about single ones, the rest follows from the concrete parser in CmdLaw.
