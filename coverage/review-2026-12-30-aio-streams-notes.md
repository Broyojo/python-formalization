# Review CJ: asyncio/streams.py (51) and transports.py (32): 81 FAITHFUL, 2 HOLLOW

## HOLLOW
1. streams.py:508 StreamReader.feed_data. Inputs run on 3.15.2: feed_data(memoryview(b'ab')) -> buffer b'ab'; feed_data([1, 2]) -> b'\x01\x02';
   feed_data((1,)) -> b'\x01'; feed_data({1: 2}) -> b'\x01'. ExtendAt gives badShape for all of them. Named in aioReaderFrame, but a memoryview is
   what BufferedProtocol code has in hand, and lists and tuples are usual wrong types. Judgement by the scope rule, not a wrong mirror.
   Mend: ask an object for "buffer" as bufsM (Trans.lean) does, then for iter; compute a tuple, list or dict of ints
   (range 0..255 ValueError, TypeError of a non-int). Only then is the generator case for these possible.
2. transports.py:316 _FlowControlMixin._set_write_buffer_limits. low=(1,), low=(), low=[1], low=b'x' with high left out: CPython
   TypeError "'>=' not supported between instances of 'tuple' and 'int'" (list, bytes alike). high = 4*low is of the same kind, so bothHold -> badShape.
   The frame speaks of "two of these"; that one argument is enough is not said, and the difftest skips it (outside_law, h is None).
   Mend: compute the comparison; for high = 4*low it is always true (low is a prefix), so the TypeError of low >= 0 follows.
   Two containers given by hand (high=(2,), low=(1,)) may stay out.

## The author's exclusions, one by one
- subclassed StreamReader: named, allowed (overrides the operation in use).
- feed_data() with memoryview or container: named, NOT allowed (above).
- size as an object with __index__ (a numpy integer in readexactly()): named; borderline, best mended next.
- separator as an object (memoryview works in CPython): named, documented kind is bytes; allowed.
- exception class instead of an instance: named, allowed. IncompleteReadError set by hand and met by readline(): named, allowed;
  in CPython readline() then returns the partial of the foreign exception.
- waiter no list/tuple/float, class name is text, sign of a nan: named, allowed.

## Missing limits (notes)
- aioStreamsFrame does not say that assert is that of an interpreter without -O; aioTransFrame does.
- aioTransFrame does not say that a __buffer__() answer that is no bytes gives NOT THE SHAPE.

## CPython
- No clear bug. A read(1) that runs while readuntil() waits, just after data came in, leaves the offset of readuntil() stale, so it can miss
  a separator that is there (seen with b'\r\n'); two readers at once are not supported. The mirror keeps the offset too.
- main of today differs from 3.15.2 in streams.py (fast path for readuntil/readline, wait_closed() after a reset, no _complete_fut); transports.py is the same.

## Not checked
- lake build, axioms audit, difftests (not run by order); StreamsDiff.lean and TransDiff.lean not read.
- WrongFlow.lean and WrongTrans.lean only by names and set-up; WrongReader.lean read.
- shared helpers (ReprB, StrB, UnpackZ, float_div_mod, keyEq) taken as reviewed before. No real loop with sockets, TLS or servers.
