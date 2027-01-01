# Review NB: 43 rows of Lib/asyncio/unix_events.py (aiounix-readpipe 15, aiounix-writepipe 17, aiounix-children 11), branch mend29land
FAITHFUL 43, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and outcome of the mirror, so mirror and body were compared line by line, and the English with both.

## Sentences to add or mend (no verdict depends on them)
1. aiounix-writepipe, _write_ready(): say that when resume_writing() calls close() or abort(), _call_connection_lost(None) is planned and is also called at once, so it runs twice (bug A). The law has it.
2. aiounix-writepipe: after a complete write of wide items _buffer is empty but the writer is registered; _close() then does not remove it. The law has it.
3. max_size is read of self; its value (262144) is nowhere.
4. The assertions of write(), _write_ready(), write_eof() and _do_waitpid() are gone under `python -O`; the frame does not say so.
5. _start() on AIX: "any exception in between closes both sockets" should say that a failure of Popen() is meant too. The law has it.
6. Frame: "a call that is made in an except clause" should also name the finally clauses (os.close() in _do_wait(), _pipe.close(), the two sockets), which the laws treat in the same way.
7. Doc comment of uwLate: "the sixth and each later one" counts from _conn_lost = 0; after a failed write (_conn_lost = 1) it is the fifth late write. The entry itself is right (_conn_lost >= 5).
8. Citations: uwFits :648 is :647; the source of aiounix-writepipe leaves out Lib/asyncio/transports.py:272-277 (_FlowControlMixin.__init__).

## Limits, judged allowed
Linux numbers (waitid flags 16777220 and 3, CLD_STOPPED 5 were printed on 3.15.2 and agree); _fatal_error() only for exceptions, as its comment says; sys.platform a text; a list and a tuple are one value (args of Thread and _add_reader, the pair of _reap()).

## Possible CPython bugs
A. Sibling of gh-156512 for write pipes. Seen on 3.15.2 with a real os.pipe(): write 200000 bytes, read them, and let resume_writing() call transport.close() (or abort()).
   - connection_lost(None) comes once, then the planned _call_connection_lost(None) logs AttributeError "'NoneType' object has no attribute 'close'".
   - Main (read today, not run) has the same lines in _write_ready() (:806-813).
   - gh-156512 and PRs 156657 and 156619 speak of selector transports only. Five searches gave no issue for pipes.
   - bugs/textlibs-asyncio-datagram-lost-twice.yaml is the datagram case; no yaml names the pipe one.
B. Wide items: gh-164755, recorded in bugs/textlibs-asyncio-pipe-write-items.yaml. Seen: 3 ints give bufsize=0 and polling, then "Data should not be empty". Sentence 2 is a further effect of it.
C. _start() on AIX: when open() fails after stdin_w.detach(), nobody closes the detached descriptor. Read only; AIX only.

## Run on 3.15.2 (t1.py, real pipes and children)
repr() of both transports (read: polling, idle, closed; write: idle, polling, closing, closed), end of file, pause and resume with their debug lines, both ValueErrors and the file left open, __del__, late writes with the warning, close and write_eof twice, abort after the loss, the AssertionError of write('s'), both TypeErrors for a name given twice, both watchers with exit 3 and -9, a child that is unknown (255), expected_pid 0. All agree with the entries.

## Least sure
- _do_waitpid: long law; the stopped-child turn, the closed loop and the path without waitid were read only.
- _start: the AIX branch was read only.
- _make_subprocess_transport: the cancelled await was read only.

## Not checked
Build, axioms, agreement of the difftests (generators read); proofs of the laws; _wrong theorems by statement only; the shared base only where used; macOS and AIX; EIO of a real terminal; a real warning turned into an exception.
