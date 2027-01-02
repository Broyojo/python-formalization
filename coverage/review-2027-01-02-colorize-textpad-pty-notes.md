# rev37A: _colorize, curses.textpad, rlcompleter, pty, sysconfig.__main__ (46 rows: 43 FAITHFUL, 3 HOLLOW)

## HOLLOW (run on 3.15.2, r1.py to r3.py)
1. Completer.attr_matches (rlcompleter-attr)
   - Input: class C with one method _b, c = C(), attr_matches('c.').
   - CPython: ['c.__class__()', ..., 'c._b()']: the second try takes all words, because word[:n+1] is word[:1] for n == 0 and is never '__'.
   - English: "'' is tried again without those that begin with '__', and then with all words". False. The Lean law (rlcWanted) is right.
   - Mend: "for '' the second try takes all words, also those that begin with '__'".
   - Also: rlcHead says "expected string or bytes-like object, got 'object'" for every object; CPython names the type
     (PurePosixPath('a.b') gives got 'PurePosixPath'). The test has no object as text, and the frame does not name it.
     Mend: NOT THE SHAPE plus a sentence, or the name of the type as an input.
2. _parse_makefile (sysconfig-makefile): the law is right, two sentences are false.
   - 'PY_CFLAGS=-O2\nPY_LDFLAGS=$(CFLAGS)\n' gives PY_LDFLAGS '-O2'; the English says empty inside one of the three PY_ values.
   - 'PY_CFLAGS=-O2\nAB=$(CFLAGS)\n' gives AB '-O2'; the English says AssertionError when PY_CFLAGS "is there already".
   - Mend: say first that $(CFLAGS) is the value that PY_CFLAGS has given to CFLAGS once it is resolved, also before os.environ.
     The AssertionError is only for a PY_CFLAGS that has been started and not ended, or that has no line and was asked for before ('AB=$(PY_CFLAGS)', 'CD=$(CFLAGS)').
3. Textbox._insert_printable_char (textpad-insert): the law and the steps are right, the summary is false at one place.
   - Window 2x4, insert_mode True, move(1, 3), do_command(ord('Z')): getyx() is (1, 3), on the Z and not behind it.
   - Mend: "..., and the cursor is behind the new character, but in the lower-right cell it stays on it".

## Notes, no verdict
- do_command: "the next or the last line" for KEY_DOWN and KEY_UP: say "the line above"; "last line" can be read as the bottom line.
- spawn: a dict as argv is a KeyError in the new process, not the TypeError of "one that is no sequence".
- _parse_makefile: "each one once": with keep_unresolved=False a name that was given up is resolved again at each later use.
- ThemeSection.__getitem__: an unhashable key is a TypeError and not a KeyError.
- textpad generator: no huge sizes for gather(); the law covers them, so no input is lost. The reversed comparisons are named in txpScope.

## Possible CPython bugs (main has the same lines today; nothing was written on GitHub)
- rlcompleter.py:207-211: the step noprefix = '__' has no effect for an empty attr, so private names never come without the dunder names.
- sysconfig/__main__.py:139: get_config_var('Py_DEBUG') == '1' compares an int with a text, so '-pydebug' seems never to be added. Read only: no debug build was tried.

## Not checked
- Windows, WASI and iOS; real ptys and spawn(); _generate_posix_vars() as a whole; a debug build.
- The proofs, a build, the audit and the difftests were not run. The shared helpers (plusM, subM, repA, fmtA, numberOf, tailM) were read only in part.
