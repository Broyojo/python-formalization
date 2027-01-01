# Review QB: 22 rows of Lib/asyncio/sslproto.py (aiossl-connection 5, -handshake 4, -shutdown 6, -data 7), branch mend30land
FAITHFUL 22, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and outcome of the mirror, so mirror and body were compared line by line, and the English with both.

## Sentences to add or mend (no verdict depends on them)
1. _fatal_error, "for a CancelledError nothing": only asyncio.CancelledError. concurrent.futures.CancelledError has the same class name and another class; CPython calls call_exception_handler for it (seen), the model does not. The frame names the limit in general (classes by name); the entry should name this case.
2. _do_write with a memoryview of wide items: count is in bytes, len() in items, so member[count:] and _write_buffer_size mix the two when count < len(). The law has it; the entry is silent. Not run.
3. _do_read__buffered: _do_read() runs at once after the handshake, so get_buffer() is called with 0 when nothing is pending. A protocol with `return bytearray(n)` then gives a buffer without room, and the connection is shut down (seen). The entry has the rule "a buffer without room"; the example would help.
4. T of _check_handshake_timeout for a float is asked of the outside (format), not computed. The entry says "format()"; the frame says it in general.
5. Comments in SslLife.lean: zcDrop :419-424 is 422-427; zcTell :408-414 is 409-415; zcEnd :409-412 is 410-413; zhComplete and zhDone end at 608, not 609. The `source` fields are right.

## Limits, judged allowed
- Each method by itself, with its calls on self asked of self: the frame says so, and other rows give those methods.
- read() gives bytes or an int, write() an int; exceptions by class names and text; no __context__.
- _on_handshake_complete() for None, an exception and the class ConnectionResetError: no other caller exists in the file.
- A bytearray is a value: the loss of later records is in the computed slice and in the English, with its yaml.

## Possible CPython bugs
A. Debug mode switched on while the handshake runs: _on_handshake_complete() raises TypeError "unsupported operand type(s) for -: 'float' and 'NoneType'" (seen with a real TLS pair in memory).
   - Main, read today and not run, has the same lines.
   - Six short searches gave no issue, which proves little. The entry describes it; no yaml in bugs/ has a name that fits. Low priority.
Mended on main after 3.15.2, by its comments or by the diff; the laws rightly describe 3.15.2:
   - gh-156275: the bytearray slice.
   - gh-161560: close with paused reading, and close or abort in data_received().
   - gh-98078: the TLS alert is sent before the close.
   - connection_lost() during start_tls() now tells the protocol.

## Run on 3.15.2 (t1.py: TLS pairs in memory; t2.py: stand-ins)
- connection_lost in 5 states with and without an exception; several pieces joined; end of file in the handshake, in WRAPPED and with paused reading.
- eof_received() of the app: true, CancelledError, ValueError, KeyboardInterrupt.
- 7 late writes (warning from count 5); writelines with b'', 'x' and bytes; partial write with a rest, and SSLError after a whole write.
- A buffer of 4 bytes and one of 0; connection_made raising; both timeouts; _fatal_error for 4 classes; _on_shutdown_complete with and without an error.
All agree with the entries, but for sentence 1.

## Least sure
- _on_handshake_complete: long law; a CertificateError and a raising getpeercert() were read only.
- _do_read__buffered: the loop keeps offset and count as a pair; the bytearray loss itself was not run again (the yaml has it).
- _fatal_error: see sentence 1.

## Not checked
Build, axioms, agreement of the difftest (generator read); proofs; _wrong theorems by statement only; the shared base only where used; eof_received in FLUSHING and SHUTDOWN, and debug lines, by reading only; TLS 1.3; real sockets; the rows of the other reviewer.
