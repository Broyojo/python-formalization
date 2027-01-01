# Review QA: 46 rows (sslproto.py 44, unix_events.py 2), branch mend30land
FAITHFUL 45, HOLLOW 1. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and result of the mirror, so mirror and body were compared line by line, and the English with both.

## HOLLOW
SSLProtocol.__init__ (:270), only for a false English sentence; the Lean law is right.
- "Then the three flags of paused flows, _eof_received and the four water marks are False and 0".
- Input: any successful call. The body sets FOUR flags to False: _ssl_writing_paused, _app_reading_paused, _ssl_reading_paused, _app_writing_paused.
- Mend: write "four" and, better, name them. No change in Lean is needed.

## To correct (no verdict depends on them)
1. Entries' notes: the lists of wrong functions stop at ucHear_wrong20 and ufStep_wrong15; the two for `from None` and __cause__ are ucHear_wrong21 and ufStep_wrong16.
2. SslState.lean, citations inside __init__: zpBuffer 276-277 is 278-279; zpTime 279-292 is 281-292; zpBio 320-332 begins at the two MemoryBIOs, behind :320.

## Sentences that the English lacks (the laws have them)
1. A timeout that is a text is the TypeError "'<=' not supported between instances of 'str' and 'int'"; a nan passes as a timeout.
2. add_flowcontrol_defaults(inf, None): low is nan, so it is a ValueError 'high (inf) must be >= low (nan) must be >= 0'.
3. _control_app_writing: with a high of 0 an EMPTY buffer pauses the protocol (see A). Worth a sentence in aiossl-flow.
4. max_size is read of self; its value (262144) is in no law. The three class attributes _handshake_start_time and the two handles are not named either.

## Limits, judged allowed
repr() of an IntEnum limit in the ValueError (whFrame leaves the repr() of a subclass out); exceptions by classes and text; objects of the outside answer
anything; tuple and list one value (the pair is a tuple in the English); two containers of one kind as high and low (named).

## Possible CPython bugs
A. set_write_buffer_limits(high=0) on a TLS transport: pause_writing() for an empty buffer, and drain() can hang.
   - _control_app_writing() (:831) asks size >= high; _FlowControlMixin pauses only for size > high. The docstring says "whenever the buffer becomes non-empty".
   - Seen on 3.15.2 (t2.py, a stand-in for the transport below): right after the call size is 0, the protocol is paused, and the wait behind drain() timed out.
     Each later _process_outgoing() with an empty buffer resumes and pauses in turn, so every second wait hung.
   - Main of today has the same comparison (read, not run). 5 + 4 searches gave no issue for it, which proves little. No yaml in bugs/ names it.
B. A second close() sets _ssl_protocol to None, so get_protocol(), write(b'a') and others raise AttributeError. Main has removed that branch. Not new.
C. A nan timeout is accepted; main refuses it now. Not new.

## Run on 3.15.2 (t1.py, t2.py; no connection)
23 pairs of limits, both contexts, 6 timeouts, all attributes after the constructor, one refused and one allowed step of state, write() with 6 kinds of data,
close twice, abort after it, __del__ twice.

## Least sure
- SSLProtocol.__init__: one wrong word; the law alone would pass.
- _control_app_writing: right, but silent about the empty buffer with high 0.
- _resume_reading: the planned function is a name with self; its body is a separate conjunct, linked by the text only.

## Not checked
Build, axioms, agreement of the difftests; the proofs of the _wrong theorems (statements only); the shared base only where used;
the entries aiossl-connection, -handshake, -shutdown and -data; create_unix_server and sendfile were read again but not run; a real TLS connection.
