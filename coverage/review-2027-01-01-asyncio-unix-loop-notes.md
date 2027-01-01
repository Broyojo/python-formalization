# Review NA: 22 rows (unix_events.py 19, selector_events.py 3), branch mend29land
FAITHFUL 22, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and result of the mirror, so mirror and body were compared line by line, and the English with both.

## To correct (no verdict depends on them)
1. aiounix-connect, source: selector_events.py:362-369 is remove_writer(); _stop_serving() is at :763-765.
2. UnixSend.lean, citations inside the _impl are off by 2 to 6 lines: ufLater 409-413, 443-448 is 403-407, 445-449; ufLost 415-425 is 409-419;
   ufFailed 414-437 is 408-431; ufWent 443-449 is 437-449; ufTry 403-449 is 400-449; ufCut 401 is 398. The source field is right.

## Sentences that the English lacks
1. _sock_sendfile_native_impl: `new_exc.__cause__ = exc` (:418) is in neither law nor text; a function without that line passes.
   utFrame covers it in general (an exception is its classes and its text), but whFrame names only the traceback and __context__. Name __cause__.
2. create_unix_server: `raise OSError(...) from None` (:318): a function without `from None` passes. Same limit.
3. create_unix_server: a path with a NUL behind its first character is a ValueError of os.stat(); it goes on and the new socket is not closed.
   The same holds for any OSError but FileNotFoundError of the second os.stat() (:339), and for a failure of Server() or _start_serving().
4. _sock_sendfile_native_impl: for a pipe, os.lseek() raises an OSError 29 before fut.set_exception(); so that one comes out, not the
   SendfileNotAvailableError. The law has it (an exception of a call goes on).
5. _check_signal: an int of more than 4300 digits is the ValueError of the digit limit, not 'invalid signal number'. The law has it.

## Limits, judged allowed
Numbers of Linux; IntEnum as its number (format() gives the number anyway: 'sig 9 cannot be caught'); tuple and list one value (the pair of
create_unix_connection is a tuple in the English only); the dicts of self answer as the outside; _sock_sendfile_native asks `await fut`.

## Possible CPython bugs (main of 2027-01-01 was read, not run; the searches gave nothing, which proves little)
A. sock_sendfile(sock, pipe, 0, 5) with fallback=True: OSError [Errno 29] Illegal seek, and no fallback. Run on 3.15.2.
   _sock_sendfile_update_filepos() is called before set_exception() and seeks in a file that cannot. Main has the same helper.
   Weak: the documentation asks for a regular file. No yaml in bugs/ names it.
B. create_unix_server(path='') and a sock that is not bound: IndexError 'string index out of range'; for path='' the new socket stays open.
   Run on 3.15.2. Main changed the function (mode=), but not these lines. The entry names both. Low value.
C. A failing siginterrupt() leaves the dummy handler installed and loses an older handle. The entry says it. Low value.
Known and recorded: the swapped arguments of ConnectionError (bugs/textlibs-asyncio-sendfile-enotconn-swapped.yaml; lines 416-417 are right).

## Run on 3.15.2 (t1.py, t2.py, t3.py; local sockets, one own directory, removed)
- Signals: 15 kinds of sig, coroutines, replacing, cancelled handle, SIGINT's default, other thread, siginterrupt failing, close while finalizing.
- create_unix_connection and create_unix_server: each ValueError, PathLike, bytes, abstract names, stale file, plain file, no permission, NUL.
- sendfile: empty file, offsets, counts None, 0, -5 and large, cancellation, closed file, BytesIO, None, a pipe, /proc, ENOTCONN by a stand-in.
- _write_to_self, _remove_reader, _remove_writer: open and closed loop, both events on one fd.

## Least sure
- _sock_sendfile_native_impl, for __cause__ (sentence 1); create_unix_server, for `from None`. Taken as limits, as in the review of os.py.

## Not checked
Build, axioms, agreement of the difftests; the proofs of the _wrong theorems (statements only); the shared base only where used;
the laws of BaseEventLoop.__init__/close were taken from their entries; TLS and a real end of the process were not run.
