# Review LC: 47 rows of Lib/asyncio/selector_events.py (transports, accepting, datagrams), branch mend28land
FAITHFUL 47, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and result of the mirror, so mirror and body were compared line by line, and each English statement with both. A wrong order, text, argument, default or count changes the log and fails.

## Sentences to add or mend (no verdict depends on them)
1. write(), "no copy": a bytearray is a value in the model, so the law does not tell the bytearray itself from a bytearray copy of it (bytes(data) is refused). CPython keeps the object itself. Say that for a bytearray this is only in the text.
2. writelines([b'a', 'x']): memoryview('x') raises the TypeError after b'a' went into _buffer, and no writer is set. The law has it; the entry should say it.
3. sendto() with a memoryview of wide items: _buffer_size goes up by the items + 8 and down by the bytes + 8. Seen on 3.15.2: 4 items of 4 bytes give 12, then -12. The law has it; the entry is silent.
4. _SelectorTransport.__init__ puts socket, sockname and peername into the very dict that is given as extra (seen). The text does not say that it is no copy.
5. max_size is read of self; its value (262144) is nowhere. _header_size has its 8.
6. Frame: "a call that is made in an except clause has the exception in the log". The stores `_extra[k] = None` (:784, :789) and len() in sgSize have it not. Exotic: only for an _extra or data with methods of its own.
7. Citations of helpers are off by 1 to 7 lines; the `source` fields of the entries are right.
   - SelServe: svTake 182-187 is 179-183, svFull 199-211 is 198-208, svTask 214-220 is 212-217, svAccept 168-220 is 168-217, svTwo 222-265 is 219-265.
   - SelWire: swLate 1072-1076 is 1071-1075, 1196-1200 is 1197-1201, 1296-1300 is 1293-1297; swBroken 1113-1119 is 1114-1120; swSent 1120-1132 is 1121-1132.
   - SelGram: sgPut 1305-1308 is 1302-1305, sgNow 1302-1322 is 1299-1322, sgLost 1311 is 1310.

## Limits, judged allowed
Linux constants; ints from send() and sendmsg(); the contents of _buffer not in the laws; exceptions known by classes and text; the plain dict as extra is covered as an argument (its item calls are asked of the outside).

## Possible CPython bugs
A. Datagram sibling of gh-156512, still on main (file read today; main was not run).
   - _sendto_ready() (:1347-1351) calls _call_connection_lost(None) when _closing is true, without a look at _conn_lost.
   - When resume_writing() calls transport.close() or abort(), the call is planned too, so it runs twice.
   - Seen on 3.15.2 with stand-ins: connection_lost(None) once, then AttributeError "'NoneType' object has no attribute 'close'" from the planned call.
   - gh-156512 was mended for the stream transport only (PR 156657). The closed, unmerged PR 156619 names _sendto_ready. No issue of its own was found.
   - The law describes it rightly. No yaml in bugs/ names it.
B. Item 3 above: same cause as gh-164755 (open), which does not name sendto(). No issue was found for it.
Known and rightly in the entries: gh-151615 (repeated call_later), conn not closed when the transport was not made (changed on main), gh-164755.

## Run on 3.15.2 (stand-ins, no network): t1.py, t2.py
Type texts of write(), address text, partial send of wide items, bytearray kept, sendmsg with a rest, write_eof with data, close/abort twice, 7 writes after the loss, EMFILE with backlog 3 (4 times call_later), wrong backlogs, __del__. All agree with the entries.

## Least sure
- _adjust_leftover_buffer and _write_send: the arithmetic is in the law, but that popleft() gives back what was put in is not (named).
- _accept_connection: long law; the link from range(backlog + 1) to the turns was read, not run in Lean.
- _write_send: not used on Linux; only the mirror was compared.

## Not checked
Build, axioms, agreement of the difftests; the _wrong theorems by statement only; the shared base only where used; TLS, a real accept loop, repr with a real selector and debug lines were not run.
