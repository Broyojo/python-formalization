# Review of 51 rows, Lib/asyncio/base_events.py (mend27, f76d23abc)
The brief says 50; the tsv has 51 rows for these nine ids (both forms of _set_nodelay count). 50 FAITHFUL, 1 HOLLOW.

## HOLLOW
- BaseEventLoop._getaddrinfo_debug (:910, aiobe-lookup). Input: `_getaddrinfo_debug("localhost", 80, socket.AF_INET, socket.SOCK_STREAM, 0, socket.AI_PASSIVE)`.
  Run on 3.15.2 through _create_server_getaddrinfo() with _debug True:
  `localhost:80, family=<AddressFamily.AF_INET: 2>, type=<SocketKind.SOCK_STREAM: 1>, flags=<AddressInfo.AI_PASSIVE: 1>`
  and the second message ends in `[(<AddressFamily.AF_INET: 2>, <SocketKind.SOCK_STREAM: 1>, 6, '', ('127.0.0.1', 80))]`.
  aioConnFrame says "an IntEnum member counts as its number", so the law says `family=2, type=1, flags=1` and `[(2, 1, 6, ...)]`.
  whFrame puts the own repr() of an IntEnum outside "unless the entry gives them", but this repr is all that the function makes.
  AF_* and SOCK_* are always such members, and asyncio itself passes type=SOCK_STREAM. socket.getaddrinfo() always answers with them.
  The difftest replaces socket.SOCK_STREAM by 1, draws only plain ints or objects, and answers with (2, 1, 6, ...).
  Mend: let an IntEnum member be a value with its number and its repr (or an object whose truth and repr are asked), say so in the frame,
  and test with real members in the arguments and in the answer. Truth and the call of getaddrinfo() are right as they are.

## Citations to correct (not counted as HOLLOW)
- aiobe-small and aiobe-subprocess: PIPE and STDOUT are Lib/subprocess.py:363-364, not 269-270 (a docstring in 3.15.2).
- aiobe-lookup: 910-946, not 910-944 (getnameinfo ends at 946); the section head in BeConn.lean too.
- aiobe-sendfile: 948-968 and 996-1015, not 946-968 and 993-1015 (993-994 belong to _sock_sendfile_fallback).

## Limits, least sure
- The "number" encoding also covers the results of _ipaddr_info(): the family is the member AF_INET, which is equal to 2. Accepted, as no text is made.
- BeConn _check_sendfile_params: the generator has no negative int of more than 4300 digits; the real answer is the ValueError of repr(). Add one.
- Server laws are one step each: that wait_closed() really ends after close() and the last _detach() is not stated as a law over a run.
- Least sure: start_tls (the reader's buffer is an object, not bytes) and _ipaddr_info (int() of rare texts rests on HttpMod.intOf).
- Constant or one-field bodies: 7 (_set_nodelay second form, connection_made, data_received, eof_received, _sendfile_native, get_loop, is_serving).

## The two bug records
- textlibs-taskgroup-base-error-keeps-cancel-count: true, reproduced on 3.15.2; today's main still raises _base_error before uncancel().
  Ordinary asyncio.run() programs hardly reach it (the loop must be run again). P4 is right. No duplicate found.
  Add as related: gh-95289 / PR 95602 (uncancel() was made unconditional for ordinary errors) and gh-155433 (count and outside cancellation).
- textlibs-taskgroup-closed-loses-child-error: true, reproduced on 3.15.2; the finally of __aexit__() is unchanged on main.
  Reached only by closing or dropping a waiting coroutine while its loop goes on. P4 is right. No duplicate found.
  The text "main was read on 2026-12-30" holds, but main now has a new block for suppressed errors before _base_error is raised; mention it.

## Other possible CPython bugs
- None new. A second _detach() after the wake-up gives TypeError "'NoneType' object is not iterable"; I found no ordinary way to it, and gh-126660 (closed) proposed the check.
- Main already changed: _run_until_complete_cb, _set_nodelay (OSError ignored), sendfile() (SendfileNotAvailableError without fallback),
  start_tls() (buffer moved on the client side too), pipes closed when protocol_factory() fails (gh-156400).

## Not checked
- No lake, lean or difftest run: proofs, audit and the 100% are the author's word. Main was read, not run.
- The shared base (Cp/Base, Ut, Wh, HttpMod) was read only where these laws use it, and not all of it.
- No row that already counts as modelled was found wrong; I did not search for other rows with the repr of an IntEnum.
