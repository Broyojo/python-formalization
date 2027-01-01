# Review IA: 8 rows of Lib/asyncio/base_events.py, commit 79602706d
FAITHFUL 8, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with the outcome (log, state, result) of the mirror, so I compared mirror and body line by line, callees of the entry included.

## Mended rows
- default_exception_handler: {'context': {'message': 'n', 'exception': ValueError('x')}} now asks repr() of the exception. An exception as message gives "ValueError found". Both seen on 3.15.2.
- _getaddrinfo_debug: a member of AddressFamily, SocketKind or AddressInfo is an object; its truth and repr() are asked, in the answer too.
- Today's change to call_exception_handler (excV 0) and to citations breaks no other row. I read the diff only.

## Limits, judged allowed
- NaN as a family or proto: named in the entry, exotic.
- A class in a list that a message shows: named; the law asks repr() of the outside, only the generator leaves it out.
- Operator of a right operand whose class is a subclass: named. int != AddressFamily is the ordinary case of it; the answer is the same either way.
- Bytes of the buffer are not in the laws: named. See the CPython bug below.

## Sentences to add (no verdict depends on them)
1. create_datagram_endpoint: an exception of sock.close() after a failed attempt goes on, and no further pair is tried (the law has this).
2. create_server: when a close() in the finally raises, the sockets behind it stay open (the law has this; the text says "all" first).
3. create_connection: `finally: exceptions = None` breaks a reference cycle; nothing of it is in the model. One sentence.
4. default_exception_handler: an IntEnum member as a value of the context is shown by its number in the law; only whFrame puts its repr() outside. A dict that contains itself ({...}) is not named.
5. aiobe-fallback: say that the transport may still hold a view of the one buffer when the next block is read into it.
6. Head of the last section in BeBind.lean: 970-991 should be 970-994.

## CPython bug (known upstream, still there)
_sendfile_fallback sends wrong bytes. It reads every block into one bytearray and gives transp.write() a view; the selector transport keeps that view, and drain() waits only above the high-water mark.
- Run on 3.15.2: loop.sendfile(transport, io.BytesIO(1 MiB)) over a socketpair with small buffers and a slow reader: all bytes arrive, the first wrong one at 8064. With bytes(view[:read]) the data are right.
- Main (read today) has the same loop with 256 KiB blocks. With that size put into 3.15.2 the first wrong byte is at 249984. Main itself was not run.
- Upstream: gh-160321 (closed; the transport's behaviour is documented) and PR gh-164193 (fix of the fallback, closed unmerged). A duplicate, so no new report.
- No yaml in bugs/ names sendfile. It is for the user to decide whether to keep a record.
Other changes on main: gh-156400 closes the socket when protocol_factory() of create_datagram_endpoint() fails; the entry rightly says that 3.15.2 leaves it open.

## Run on 3.15.2
t.py: the refusals and texts of create_connection, create_server and create_datagram_endpoint (wrong tuples, no common family, bytes path, options with a sock, no local address, failed bind, duplicate hosts, [] and bytes as hosts). All agree with the entries.
s_plain.py, s_copy.py, s_main.py: the corruption above.

## Least sure
- _sendfile_fallback: the law is an order of effects, so it cannot show the corruption.
- create_connection: that each function of the generator has the address of its own turn is tied to the main law by the difftest only (said in the notes).

## Not checked
- The build, the axioms, the difftests' agreement; the _wrong theorems were read by statement only.
- Shared base (Cp/Base, Ut, Wh, Trans) only where used. Happy eyeballs with several attempts at once, IPv6 and the debug lines were not run.
- _create_connection_transport and _create_server_getaddrinfo are `todo` in the tsv too, but were not in the brief; review CS has both FAITHFUL.
