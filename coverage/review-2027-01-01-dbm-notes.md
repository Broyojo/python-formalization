# Review VA: 46 rows (dbm 2, dbm.dumb 22, dbm.sqlite3 14, ssl 5, proactor_events 2, selector_events 1), branch mend32land
FAITHFUL 45, HOLLOW 1. Read only: no lake, lean or difftest was run.

## HOLLOW
1. dbm/sqlite3.py _Database.keys (:121, dbmlite-items).
   - Input: any open database, `q.keys()`. Seen on 3.15.2 with set_trace_callback(): 'SELECT COUNT (key) FROM Dict', then 'SELECT key FROM Dict'.
   - Cause: super().keys() is a KeysView, and list() asks it for its length as a hint; that is len(self), so _Database.__len__() runs its statement.
   - Outcome differs too: in a subclass whose __len__() raises ValueError('len'), keys() raises that ValueError (seen). A TypeError is passed over.
   - Law: DmsKeys = "MutableMapping.keys", then iter and next only. The English says "when it is iterated". No limit is named; dbmdumb-items does name it, with the reason that it is nothing for a dict, which is not so here.
   - The difftest does not reach it: the view in `Under` is a list or an object without __len__().
   - Mend: after iter() ask len() of the view (TypeError passed over, other exceptions go on), say that this runs the COUNT statement, and give the view a length in the generator.
     Naming the limit alone would leave out what each call does.

## The 8 mended rows
All reported faults are gone. Handled exception: right for sendfile, _loop_writing, sendto (no such call) and _sendto_ready. Nothing false came in with an ordinary input.

## Sentences to add or to change (no verdict depends on them)
- dbmDumbFrame: "Not covered: an _index that is neither None nor an object; one that __init__() made is a dict" can be read as if the ordinary dict were left out. dmbIterOf gives NOT THE SHAPE for a dict that stands as a value (newV, which _update() itself sets). I took the first sentence of the frame ("the index ... are objects of the outside"). Better: "the dict that __init__() made is such an object".
- dbmdumb-items: self[bytearray(b'k')] = v passes the type check, then sets _modified, and then is a TypeError of the dict (unhashable). Worth a sentence.
- dbmdumb-make: "a mode that is neither a number nor an object" is named as not covered, but None is covered by law and generator (TypeError of &). Delete or narrow it.
- dbmdumb-make: a line that does not parse is a SyntaxError or ValueError of literal_eval(); only the unpacking is described. The line `'ab'` is taken, as key b'a' with 'b'.
- dbm-open: "The next open() does not look for them again" is not true after that ImportError, when _defaultmod is still None.
- dbm-open, notes: "a read(16) that gives no bytes" means no bytes object; an empty file is covered and gives ''.
- with statements inside an except clause (_create, _update): __enter__() and __exit__() of the file have the handled exception in Python, and withV does not log it. The frame says that each call there has it. A file of io does not look.
- aiopro-datagram: abort() after connection_lost() has been called returns early and keeps the deque, so sendto() buffers then too.

## Limits, judged allowed
Little-endian machine; `index`, files, SQLite and ast.literal_eval as the outside; an as_uri() or os.fsencode() of a wrong kind; cert_time or PEM text that is an object of the outside (set, memoryview); `//` of an odd size object in reorganize().

## Possible CPython bugs (Lib/dbm of today's main is identical to 3.15.2; nothing was filed)
- dbm.sqlite3 keys() counts the whole table before it reads it. Cost only. One search gave no issue.
- dbm.dumb with a bytearray key: known, gh-158217, open.

## Run on 3.15.2 (one small script)
sqlite3: a name with `? #%`, keys(), list(), None and list keys. dumb: nine odd lines of a .dir, bytearray key, mode None. dbm: empty file, None, NUL, flags 'x', 'rn', None.

## Least sure
- dumb iterkeys: see the first point above.
- sqlite3 keys: HOLLOW by the rule that the order of calls is part of the law; the list that comes out of an ordinary database is right.

## Not checked
Build, axioms, difftest agreement; proofs; the _wrong theorems of Dbm by name and count only; dbm.gnu and dbm.ndbm (not built there), Windows, real KTLS; shared helpers (RepW, UnpackS, Caught, For) only as far as used. The author's live3.py was read, not run again.
