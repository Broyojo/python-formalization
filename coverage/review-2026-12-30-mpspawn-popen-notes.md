# Review of spawn.py, forkserver.py, popen_fork.py, popen_spawn_posix.py, popen_forkserver.py (47 rows)

47 FAITHFUL, 0 HOLLOW. No row was found for which a law is false on an input in scope.

## Limits judged
- Linux only (Windows branches of set_executable, spawn_main, get_preparation_data): named in snFrame, allowed as a platform limit.
- sys.argv as a text or an object in freeze_support: named in the notes of mpspawn-line. sys.argv is documented as a list; list, tuple, None and int are covered. Allowed.
- ensure_running with a sys.argv that is no list (a tuple works in CPython, `args += sys_argv`): named, allowed, but the narrowest of the limits.
- connect_to_new_process with fds that is no list: named; the only caller in the library passes the list self._fds.
- popen_spawn_posix._launch succeeds in 29% of its cases (figure from the author): the success path and all failure points are one relation, so this is no gap.

## Sentences that are missing (notes, not HOLLOW)
1. `python -O`: the asserts of spawn_main (:102), connect_to_new_process (:102) and main (:299, :349) are then not there. In main, os.read(alive_r, 1) stands inside the assert, so under -O it is not even called. The frames snFrame and fkFrame do not say that asserts are on; Sy/Entries.lean has such a sentence.
2. fkFrame does not say that a run which never ends (the select loop) has no outcome. cnFrame says so for connection.py.
3. All three frames say that a call made while an exception is handled has that exception in the log. Not so for: exc.add_note() in noteIt, the repr and == asked in preloadMain, preloadOne and importErr. The laws are right, the sentence is too wide.
4. Citations slightly off in docstrings of Pf/Popen.lean: forkIt says :73-79 (is :74-80), childRun says :80-88 (is :82-90).

## Rows least sure of
- forkserver.main: largest law. The table after an exception, the exit of the with block and ECONNABORTED were traced by hand only.
- ForkServer.ensure_running: because of the tuple limit above.
- spawn_main, set_executable: only if a platform limit is not accepted for a branch of the body.

## Possible CPython bugs (the five files on today's main are identical to 3.15.2)
- forkserver.main ends when a client hangs up in the handshake: ConnectionResetError is not in the except clause (:397) and is raised again at :440. Already open upstream as gh-162521 ("forkserver exits on Linux when a client hangs up during the handshake"). That deliver_challenge() raises ConnectionResetError there was confirmed on 3.15.2 with a socketpair; the server itself was not run.
- Descriptors left open, by reading only: popen_fork._launch when the second pipe() or fork() raises; connect_to_new_process when the second pipe() or getfd() raises. Not searched upstream.

## Not checked
- Lean build, Audit and difftests were not run; the 100% figures are the author's.
- The shared step relations below these files (InC, RepW, PlusAt, iterZ, Unpacks, Runs) were taken as reviewed; read here: inN, itemGet, eqM, getOr, setV, withA, withB, withK, For, kdOf.
- Of the wrong functions in Rows.lean the statements were read, not their proofs.
- There are no other rows in these five tsv files (each has only its header besides the 47), so no row that already counts was judged.
