# Review of 57 rows: connection.py (29), dummy/__init__.py (15), dummy/connection.py (13)

57 FAITHFUL, 0 HOLLOW. No row that already counts as modelled was found wrong (only _init_timeout to _ConnectionBase, Cn/Base.lean, was read, in passing).

## Limits that the author added
- Sign of a nan: named in csFrame. It needs a nan timeout in wait(), and only copysign() or the bits show it. Allowed.
- Float errors and float counts of _winapi: named in csFrame. _winapi gives ints by its documentation. Allowed. A float maxsize stays inside the law (300.5 checked in _recv_bytes).
- NOT THE SHAPE: `|` of constants and a len() that is no int are named. The badShape branches of leM (two containers of one kind) and of decU cannot be reached from these rows: the right side of <= is 0.0, and the strict codec gives only named errors.

## Missing sentences (notes, not HOLLOW)
1. list(x) also asks x for __len__ (length hint) after __iter__. The law asks only iter and next. active_children() on an object with a __len__ showed both calls. A real WeakKeyDictionary has one, without a visible effect. Also Namespace.__repr__ (items()).
2. _MAX_PIPE_ATTEMPTS (100), BUFSIZE, INFINITE and WAIT_OBJECT_0 are globals that the bodies read; the laws have their numbers. A program that patches them is outside; csFrame does not say so.
3. csFrame says that a call made in an except or finally clause has the handled exception in the log. The setattr of `self._send_ov = None` and `self._unlink = None` and the attribute reads there do not have it. Say "a call of a function or method".
4. mpconn-winpipe: "An OSError of all this (with a winerror of ERROR_BROKEN_PIPE) becomes EOFError()" should also say that another OSError goes on. The law has it.
5. ProcessHere has the same conjunct PassesAt twice, for freeze_support() and shutdown(). Correct, as the bodies are equal.
6. The header of Cn/PipeConn.lean says :278-385; the class is :279-382. The entry has the right lines.

## Behaviour checked on 3.15.2 with stand-ins (t1.py, t2.py, t3.py)
- Value.__repr__: each member is made a text before the next is read. This looks wrong in the source, but the run confirms it.
- accept() of dummy: "Value after * must be an iterable, not NoneType", also for int and float.
- Listener(): a false address is asked for its truth twice, as in the law.
- wait(): timeout 0 asks select() twice when no time passes; 1 then 0.5; -3.5 once.
- _send_bytes and _recv_bytes: 12 and 63 combinations of the wait, the result and maxsize; endings and handled exceptions are those of the law.
- dummy poll(): None, 0, -1, 0.0, 'a', a class, and None with something there.

## Possible CPython bugs
- Known: _exhaustive_wait (connection.py:1066) has `&` for `and`: gh-156070, PR gh-156071 open; still so on main (:1072). Not one of these rows.
- textlibs-mpdummy-poll-none: dummy/connection.py of today's main is the same as 3.15.2, so it is still there.
- Minor: Client(address, authkey='text') connects first and raises TypeError then, while Listener() checks before it opens anything. The same on main; two searches found no issue. The laws have it as it is. It may be too small to report.
- main differs from 3.15.2 in Client/SocketClient (family is passed, AF_INET6). It matters only when the version is moved.

## Easy bodies (13)
Listener.address, last_accepted, __enter__; freeze_support, shutdown, Value.value (both); dummy Listener.close, address, __enter__; dummy Connection.close, __enter__; Manager.

## Not checked
- Nothing was built and no difftest was run: "proven" and "100%" are the author's.
- The Windows rows were compared with the source and stand-ins, not with a real Windows.
- Of the wrong functions those in WrongSock.lean were read; of WrongPipe.lean only the comments, of Du/Wrong.lean only PollForever.
- The shared helpers (RepW, StrB, EncodeBy, utf8Decode, F64) were read in part and otherwise taken as reviewed.
