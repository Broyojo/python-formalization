# Review O: bdb (7), expatbuilder (8), pdb find_function and the commands for breakpoints (23)
36 FAITHFUL, 2 HOLLOW (Pdb.do_commands, Pdb._compile_error_message)

## Limits that the English lacks
- pdb-commands, pdb-clear: "An exception is known by the name of its class; a subclass of KeyboardInterrupt or EOFError, which `except` takes too, is outside." Run on 3.15.2: a subclass of KeyboardInterrupt from the loop brings the old commands back, and a subclass of EOFError from input gives the default; the propositions let an exception with another name go on.
- pdb-commands: "The loop leaves the entry of the number in `commands`" (or state the KeyError, see the HOLLOW row).
- pdb-usage: "The answer of _compile_error_message is an _rstr, which %r writes without quotes" (to be stated, see the HOLLOW row).
- pdb-break: the bound n for links in sys.path is a parameter of the law; say "links as in pdb-lookupmodule". For links in a circle CPython hangs.
- pdb-break: linecache has two sources in the law (Env.lines with globals for checkline, W.files for set_break); the entry says it, but not that they agree in CPython when the file is in the cache.
- pdb-break: "eval may change the debugger; that is not modelled" (it says only that what eval gives is given).
- pdb-clear, pdb-enable-disable: the ValueError of a line or number of more than 4300 digits is in the propositions, not in the English.
- xb-document: what the start tag does with a filter at the top of a fragment is outside; the English says "below an element", which is enough, but xb-fragment-filter could be named.

## Small things
- pdb-break: "with its error" of set_break is any text that is not empty; that this is "Line f:n does not exist" is in the bdb entries.
- Model citations end a little early: do_condition :1763-1791 (body to 1793), do_ignore :1797-1838 (to 1840). No other wrong citation found among those I looked up.
- pdb.clear: "each that there was is told" only when clear_all_breaks raises nothing; the proposition says both.

## Run on 3.15.2
do_commands with a loop that deletes the entry (KeyError), with a subclass of KeyboardInterrupt, with the real cmdloop (print(f'{x}') is stored with a blank, !c = 1 is dropped, silent, c ends it, EOF writes an empty line); about 25 arguments of break and tbreak, also without a frame; ignore with 4300 digits; condition '1 ' and '1  x'; clear with a bad line, a line without a breakpoint, a number twice; enable '0 x 1'; commands 0 and -1; the type of _compile_error_message.

## Not checked line by line
- Proof scripts; no build, no audit, no difftest. That the entries are proven is read from the registry and the theorems named.
- Definitions of bdb used by the commands (setBreak, getBreaks, clearBreak, clearAll, deleteMe, canonic): read or searched, not reviewed again. intOfStr, doLower, unicodeRepr, splitlines: by name only.
- DocLaw, ExpatElem, ExpatSub, Ok, Pre, Enter beyond its first fields, Removed, unlink: as reviewed before.
- The wrong functions of Pdb/CmdWrong.lean: by their comments; those of Dom/ExpatFrag.lean and ExpatMake.lean: read. ExpatFltWrong.lean, Bd/*Wrong.lean: names in the entries only.
- difftest: textlibs_pdbcmds.py and its handler read; textlibs_bdb.py and textlibs_expatbuilder.py not read again.

## Patterns
- All 15 withdrawn rows of bdb and expatbuilder, and find_function, are mended; the old wrong function is now a refuted one in Lean each time.
- The laws of Pdb are complete (`_only` leaves one function), so what is left is where the model is not CPython: a dict delete that cannot fail, and the type of a text.
- Easy bodies (9): __init__ of the tracer, FragmentBuilder.parseFile, parseFragmentString, _format_exc, message, error, _pdbcmd_restore_lastcmd, do_tbreak, bar.
