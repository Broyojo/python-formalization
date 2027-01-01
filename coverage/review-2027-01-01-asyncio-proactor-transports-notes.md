# Review SA: 43 rows of Lib/asyncio/proactor_events.py (aiopro-base 13, -read 7, -write 7, -sockets 8, -datagram 8), branch mend31land
FAITHFUL 41, HOLLOW 2. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and outcome of the mirror. Mirror and body were compared line by line, and the English with both. No mirror or law was found wrong: both HOLLOW rows are false English sentences.

## HOLLOW
1. _ProactorDatagramTransport.sendto (:490, aiopro-datagram). Sentence: "without an _address a datagram is buffered although the connection is lost".
   - Input: a transport without address; transport.abort(); transport.sendto(b'x', ('h', 9)). Seen on 3.15.2: AttributeError "'NoneType' object has no attribute 'append'". The same after _fatal_error(ValueError()).
   - Cause: _force_close() of the base sets _buffer = None. Only after close() is the deque still there, and the sentence true.
   - Mend: "... is buffered after close(); after abort() or a fatal error _buffer is None, and an AttributeError with that text is raised". The law already has it.
2. _ProactorBaseWritePipeTransport._loop_writing (:374, aiopro-write). Sentence: another OSError goes to _fatal_error(), "one that a method of the protocol let out too".
   - Input: a protocol whose resume_writing() raises OSError, at the end of a write. Seen on 3.15.2: call_exception_handler('protocol.resume_writing() failed'); _fatal_error() is not called and the transport stays open. pause_writing(): the same.
   - Cause: transports.py, _maybe_pause_protocol() and _maybe_resume_protocol() catch all but SystemExit and KeyboardInterrupt.
   - Mend: delete the clause, or say "one that _maybe_resume_protocol() or _maybe_pause_protocol() of a subclass lets out too".

## Sentences to add (no verdict depends on them)
- _set_socket_extra: "there is no sockname" after an OSError is not true when extra had one: it stays (seen with extra={'sockname': 'old'}). No caller in asyncio gives one.
- _loop_reading: say that data of a read that was done before close() still goes to the protocol (seen). It follows from (3), but is easy to miss.
- sendto() with a memoryview of wide items: _buffer_size grows by items + 8 and shrinks by bytes + 8. Law right, entry silent. Same cause as gh-164755.
- max_size (262144) is read of self; its value is nowhere.
- _call_connection_lost: when shutdown() raises, _sock stays open and _called_connection_lost False (seen). "leaves the later ones undone" covers it.

## Limits, judged allowed
Stand-ins for loop, proactor and futures; assertions without -O; a tuple and a list as one value (utFrame, whFrame), so sendto(b'x', ['h', 9]) with _address ('h', 9) is not told apart; other keyword arguments of _ProactorWritePipeTransport.

## Possible CPython bugs (main of today read, not run)
A. sendto() after abort() without an address: HOLLOW 1. Main has the same lines. Three searches gave no issue. The selector transport keeps its deque.
B. resume_reading(), pause_reading(), resume_reading() in one turn while no read is under way: _loop_reading is planned twice and recv_into() is called twice on the same _data (seen with stand-ins); _read_fut keeps the second only. By reading, the callback of the first then fails its assertion and its data is lost. Three searches gave no issue.
C. data_received() after close(): the comment in the body says that such data is ignored, and the docs say that no more is received. No issue found in one search.
D. _call_connection_lost() after a failing shutdown(): mended on main (try/finally, ENOTCONN and ConnectionError caught).
E. TypeError of sendto() with an unfilled %r: mended on main.

## Run on 3.15.2 (stand-ins, Linux): t1.py, t2.py
Besides the above: type and address texts, _pipe_closed() in four states, the waiter twice, the warning from _conn_lost 5 on, an empty datagram (not given on), an OSError while reading (no further read), __del__, abort() in error_received().

## Least sure
- _loop_writing (:374): the law is right, and "let out" can be read more kindly.
- _loop_reading (:278): the longest law; exceptions in its handlers were read only.

## Not checked
Build, axioms, agreement of the difftest (its generators were read); proofs; the _wrong theorems of Base and Read and a part of Write by statement only, those of Gram and the rest of Write not at all; shared helpers by definition only; real Windows futures, pipes and sockets; the other three entries of the file.
