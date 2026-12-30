# revBP: 37 rows (Lib/site.py 29, socket.py 6, mock.py 1, wsgiref/handlers.py 1)

## Limits that the English lacks or says badly
- site-messages: "sys.version_info has five members, and the fourth is a text" (now only the first two are named; this row is HOLLOW).
- site-builtins: "the ImportError has a name" reads as if name None were left out. The law covers None (it is reported). Say: "the name of the ImportError may be None; reading it does not raise AttributeError".
- site-directories: "!= is asked with both operands, whichever of the two answers; a right operand that is an object is not in the difftest."
- site-directories: "A prefix is hashed twice (in, add); hash() gives the same both times."
- socket-state: int() in %i is the number of an object by __int__ or __index__; a subclass of str or bytes, and a subclass of int with an __int__ of its own, are not covered (HOLLOW).

## The limits that the author reports
- getuid and getgid without objects: a gap of the test, not of the law. No defect.
- ImportError without a name: see above; the common case name None is in the law and in the test.
- version_info begins with two ints: enough for _getuserbase, _get_path and getsitepackages, not for _warn_future_us.
- platform, os.name, os.sep, winver as texts: every real case is kept.
- prefixes read at once: no loss for a list or tuple.

## Shared helpers changed since b58b8afa
- itemAt / seqIn: tuple, list, bytes and bytearray by their members, with the IndexError text of each. log_exception still holds.
- plusM / PlusAt (Sk/Plus.lean) for plusBy and moreOne, lessOne: right for all values with an int on the right (run). List += asks nothing and keeps the object.
- intI is used by socket.__repr__ only; noSetX(k, v) of Sk by makefile and is_hop_by_hop.
- Fi: only a sentence in an entry. Ut: only get_original.
- No counted row was found that no longer holds; no extra line in verdicts.tsv.

## Patterns
- A call that asks for the handled exception by itself (sys.exc_info(), exc.name) stands without that exception. `handling e` in Pdb/Out.lean exists for this.
- Two new objects made with no call between them need the numbers 0 and 1. The difftest writes 0 for each, so it cannot see the mistake.
- An operator of the outside named after a builtin (int) is right only for the objects on which the two agree.
- A limit names what one function of the entry needs, not the strictest one.

## Not checked line by line
- The proofs of the _iff theorems and the evaluation of the wrong functions; that entries are proven is from coverage/registry.tsv.
- Helpers of earlier modules (InAt, FmtA, RepW, iterX, starX, strSplitlines, SizeAt, Binary64) were read or taken as before, not compared with C again.
- The parts of the socket, mock and wsgiref laws that the mend did not touch.
- The difftests were read for what they generate, not run. New uses of plusM and itemAt in the other wsgiref files belong to the other reviewer.
