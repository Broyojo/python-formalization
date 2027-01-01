# Review LB: 30 rows of Lib/asyncio/base_subprocess.py, 20 of Lib/asyncio/selector_events.py (sock_*), commit 6e722dd0f
FAITHFUL 50, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with the outcome (log, state, result) of the mirror, so I compared mirror and body line by line.
A wrong function that changes a call, its arguments, their order, an exception or the answer does not pass such a law.

## Sentences to mend (no verdict depends on them)
1. aioselect-sockread, notes: "ssStep_wrong1 to 58" and "ssDone_wrong1 to 66" name theorems that do not exist. The files have ssStep_wrong29 to 58 and ssDone_wrong59 to 66.
2. aioselect-sockwrite: "In these four callbacks ... any other exception goes to fut.set_exception()" holds for the exceptions of the socket's calls only. One of _ensure_fd_no_transport() (RuntimeError), _add_writer(), _add_reader(), fileno() or set_result() goes on. The law has this right.
3. aioselect-sockread: a cancelled handle means "another callback has taken the place". It may also mean that the program called loop.remove_reader(fd).
4. aioselect-sockwrite: for wide items the entry speaks of a full send only. After a partial send view[start:] skips data (the yaml says so).
5. aioBaseSubFrame: "a call that is made in an except clause has the exception that is handled in the log". The steps of a loop over an object (iter, next) in the except clause of _connect_pipes(), and the item stores in the finally of _sendfile_native(), do not have it in the model.
6. sock_connect, _sock_connect and _sock_connect_cb: `finally: fut = None` breaks a reference cycle and is not in the model. One sentence.

## Limits, judged allowed
Linux constants; send() and getsockopt() give ints; str(returncode) never raises; a signal counts as its number; errno and args of an OSError are not kept, only class and text; an object stands for _pipes, _exit_waiters and _pending_calls.

## CPython bugs (both known)
- _sendfile_native(): when `await transp._make_empty_waiter()` is cancelled, nothing is restored. Seen on 3.15.2 (loop.sendfile() cancelled while 200 kB wait in the buffer): the transport is missing in loop._transports, reading stays paused, write() gives RuntimeError "unable to write; sendfile is in progress", and abort() logs an InvalidStateError.
  Main has the await inside the try (gh-157025, PR gh-157027, 2026-09-07). The entry is right for 3.15.2: "When the wait before it fails, none of this is done."
  No yaml in bugs/ has this name; whether to keep a record is for the user to decide.
- sock_sendall() with wide items: gh-164755, recorded. Main has the same two comparisons.
Other changes on main in these bodies: only `finally: fut = None` / `waiter = None` (gh-165036).

## Run on 3.15.2
a.py: class and text of OSError for 15 numbers; _start() that raises KeyboardInterrupt and the one that is not overridden; all() with a StopIteration of .disconnected and of its truth; the assertion texts; the UnboundLocalError of _connect_pipes().
b.py: the ValueError of all eight sock_ methods in debug mode; empty sendall; a cancelled sock_recv() and its reader; recvfrom_into(nbytes=None); a refused connect to localhost; a missing Unix path; repr() of a transport that runs, has ended, is closed; kill() and terminate() after the end; get_pipe_transport([]).
All agree with the entries.

## Least sure
- _sock_connect and _sock_accept: sentence 2, if it is read as a claim about _ensure_fd_no_transport() too.
- sock_sendall: the law of the endless wait is about one later call, and the English carries it to all later calls.

## Not checked
- The build, the axioms, the agreement of the difftests (generators read).
- Shared base (Ut, Wh, Cp, Sk) only where used. The proofs of the laws were not read.
- PermissionError of kill() and a cancelled _connect_pipes() in a real process; only read.
- Main was read, not run.
