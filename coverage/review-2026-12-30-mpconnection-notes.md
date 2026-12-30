# Notes, reviewer revCA: Lib/multiprocessing/connection.py, 32 rows

30 FAITHFUL, 2 HOLLOW (address_type, recv_bytes_into).

## Sentences that the English lacks
- mpconn-messages / cnFrame, list of NOT THE SHAPE: add "a tell() that gives no int" (IntoRest: IntIs of offset + size). BytesIO.tell() always gives one, so no verdict depends on it.
- mpconn-frames: add "a length is no negative number and below 2**64". It is only in the docstring of FrameOutAt; for a negative answer of len() the law sends the header of 0 (n.toNat). No real len() gives that.
- mpconn-families: the English of address_type says ValueError for each value that is_abstract_socket_namespace() refuses with False; this is false for a tuple subclass (the HOLLOW row).
- mpconn-messages, notes: the float and object offsets of recv_bytes_into are named in the notes only, not in the statement. "Object" there does not mean IntEnum (it counts as its number by whFrame).

## The author's three limits
- _send without a bytearray: accepted. send() gives the memoryview of dumps(), send_bytes() a memoryview slice, _send_bytes() bytes (struct.pack, header + buf). None is a bytearray. It works in CPython, so one more clause (kindName "bytearray") would remove the limit.
- Float offsets in recv_bytes_into: not accepted (int/float mixes are inside by the scope rule).
- Slices logged by parts: accepted, the parts fix the slice.

## Run on 3.15.2
- address_type(namedtuple('E','')()): TypeError: not enough arguments for format string (got 0). An empty str subclass, [], {}, b'', None, 0: ValueError as in the law.
- recv_bytes_into(bytearray(8), 0.0 / 2.0 / nan): TypeError: slice indices must be integers or have an __index__ method, and the message is gone from the pipe. -1.0, 9, None and "a" fail before it is read.
- The ordinary use of send_bytes, recv_bytes, recv, poll, recv_bytes_into (bytearray, array), and _send with partial writes: as in the laws.

## Not checked line by line
- The proofs (..._iff) and the refutations in Wrong.lean and WrongConn.lean: statements read, not the tactics.
- Shared helpers: bytesText, strM and numT (repr and str of bytes and big ints), F64.add, float_richcompare; the generators of textlibs_cpprocess.py. No difftest was run, so how often success paths are reached was judged from the generators only.

## Patterns
- A `%` with an argument that may be a tuple subclass needs Pct or PctR and not RepW/StrA.
- A subclass generator with only a str subclass hides tuple subclasses.
