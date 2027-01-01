# revXA: Lib/bz2.py (22), Lib/lzma.py (19), Lib/compression/_common/_streams.py (14)
55 FAITHFUL, 0 HOLLOW.

## Notes, none of them a reason for HOLLOW
- Line numbers in the doc comments of Lzb/Files.lean and Lzb/Streams.lean are often one or two off (the `source` fields of the entries are right): lzWithB says lzma.py:116-117, it is 118-119; lzFileOf 115-125 / 78-86, it is 117-127 / 80-88; lzReader 128-130 / 89-91, it is 129-132 / 90-93; lzCheck 307-316 / 301-310, it is 305-314 / 300-309; lzWrap 319-323 / 315-319, it is 320-324 / 314-318; lzbLast 88-93, it is 90-95; lzbMake 37-93, it is 37-95; lzBlock 85-86, it is 83-84; lzRenew 90-91, it is 88-89.
- "what is behind the last stream is garbage then" (compression-reader-read, bz2-once, lzma-once): the same happens to a damaged second stream, whose data is lost without an error. The behaviour is stated rightly, only the reason is too narrow.
- Not said: lzma open() and bz2 open() leave the file open when text_encoding() or TextIOWrapper() raises (the law has it).
- Not said: after seek(2.5) raised its TypeError the reader is already rewound and a block is consumed (the law has it).
- _bz2: the entries say that a stand-in module is used where the interpreter has none. The difftest replaces both classes by random objects anyway, with or without _bz2. The attributes and exceptions of the real ones (eof, needs_input, unused_data, OSError) are among what these do. python3 on this Mac is 3.15.2 with a real _bz2; the statements were run there for both modules and agreed.

## CPython
- A damaged second stream (valid magic) is dropped silently in 3.15.2; today's main tests stream_magic and raises. Already mended there, so nothing to report.
- BZ2File.writelines() promises the number of bytes in its docstring and returns None (run on 3.15.2; the same text on main). Documentation only.
- LZMAFile(f, format=FORMAT_RAW) without filters raises ValueError, and then the finalizer prints an ignored AttributeError, for close() reads a _buffer that was never set. The order of these steps is the same on main. Small.

## Not checked
- lake, the audit and the difftest were not run. The shared helpers (Ut, Sk, Wh, Aio, Cp) were read only where these bodies use them, and not all of their proofs.
- The zstd rows that share definitions were no part of the task.
