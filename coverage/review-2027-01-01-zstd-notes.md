# revXB: zstd (22 + 10), dbm/sqlite3 keys (1), pathlib/types (3)
FAITHFUL 36, HOLLOW 0. Read only: no lake, lean or difftest was run.

## The four rows that were HOLLOW
- _Database.keys: mended. ListH asks iter(V), then len(V) with a TypeError passed over, then the members. Seen on 3.15.2: 'SELECT COUNT (key) FROM Dict', then 'SELECT key FROM Dict'; a ValueError of __len__() comes out, a TypeError does not.
- anchor, parts: mended (text). Logged order on 3.15.2: vfspath, parser. For name and parents: parser, vfspath. For suffix, stem, suffixes: parser, then name. The notes say the same.
- relative_to: mended. PurePosixPath and Path as other give 'can only concatenate tuple (not "_PathParents") to tuple', with and without walk_up; parents that is [], 5, None, 2.5, 'x', b'x' or {} gives the same text with its type. The generator has these cases.
Nothing false was found in what the mend added.

## Sentences to add or to change (no verdict depends on them)
- zstd-file-write: "an unhashable mode is a TypeError" is not so for a set: flush({1}) is the ValueError (a set is looked up as a frozenset). Exotic.
- Citations, each off by one to three lines: zstd-open is :296-347 (source field and comment of lzsOpen say 345); lzsText is :327-339, not 336; in lzsHeld getattr is :106, not 105; lzsFlush is :104-111, not 110; lzsLast is :112-119, not 111.
- zstd-dictionaries: kind stands for __qualname__ in Q and for the tp_name in the text of join(). No run uses both for one object, but a sentence would help.
- Frame: the setting of an attribute in a finally clause is logged without the handled exception, like a reading; only reading and truth are named.
- zstd-once: a cut frame is the ZstdError here, and an EOFError in ZstdFile.read(). Not said, and not wrong.

## Limits, judged allowed
What _zstd itself checks (level and options together, a zstd_dict of a wrong type, the range of a level, dict_size <= 0) is the outside's answer and not in the laws. unused_data without an end. FLUSH_BLOCK or FLUSH_FRAME of a subclass that is no int. An own __radd__() of other.parents; a parts of p that is no tuple. A view that is no KeysView.

## Possible CPython bugs
- Known, open: gh-155286 (fix in gh-155342). ZstdFile(f, 'w').close() without a write() writes nothing, since last_mode is FLUSH_FRAME from the start, and ZstdFile on the empty file raises EOFError; lzma writes a valid empty file. Run on 3.15.2; _zstdfile.py of today's main is the same. The law agrees (last_mode == mode). A sentence in zstd-file-close or zstd-file-write would help.
- Small: ZstdFile(f, 'rbb') says "Invalid mode: 'rb'", which is a valid mode. Not searched.

## Run on 3.15.2 (one small script, no files made)
Modes, level, options, zstd_dict, kinds of file; write of array, cast memoryview, str, None; flush with 12 modes; all methods of a closed file and of the wrong mode; close() twice, and with a write() and a close() of the file that raise (state and sys.exception() as in the law); open() with 15 argument lists; decompress() and ZstdFile on seven kinds of trailing bytes, cut and empty input; FrameInfo; train_dict and finalize_dict with wrong types, empty samples, and the arguments handed to _zstd; bounds; the pathlib and sqlite cases above.

## Least sure
- train_dict, finalize_dict: two meanings of kind, see above.
- ZstdFile.flush: the set as mode.

## Not checked
Build, axioms, difftest agreement and proof terms. The _wrong theorems by number, and a few by content. Shared helpers (RepW, EqZ, LtZ, For, FmtA, InAt) were sampled.
