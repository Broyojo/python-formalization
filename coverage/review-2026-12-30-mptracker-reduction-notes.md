# Review of the multiprocessing rows (56): 55 FAITHFUL, 1 HOLLOW

## HOLLOW
- reduction.py:223 `_reduce_partial` (mpreduction-reduce). Input: `p = functools.partial(f)`, whose keywords are empty.
  CPython builds a new `{}` in each call (run on 3.15.2: the third members of two answers are two objects, and none is p.keywords).
  Mirror and law give the unmarked `V.dict .nil`. utFrame, which this entry includes, says that a dict the function makes is
  marked (newV) and that a shared one, or one that was there before, is another value. So the law describes a function that
  returns one shared module-level `_EMPTY = {}`, and that wrong function passes. AGENTS.md asks for a conjunct here.
  Mend: `newM 0 (V.dict .nil)` in the mirror, NewIs in the law, "a new {}" in the English, the mark in the difftest, and a
  wrong function with the unmarked dict (as `sharerInit_wrong2` does for `_cache`).

## Repairs (first 10 rows)
- sharedctypes: a true answer of `__exit__` drops the exception and gives None. In law, English and test. Fault gone.
- shared_memory: empty iterator, wrong item types with cut names, float subclass and nan, closed lists, positions: all gone.
- I found no new fault in the counted rows that were touched. No counted row is wrong as far as I read.
- Note: the English of mpshlist-get says that behind close() the positions -n..n-1 give the TypeError "in the three methods";
  the conjunct for `_get_packing_format` (GetsFmt.shut) is for k >= 0 only. Add negative k or change the sentence.

## Removed test inputs
- reduction, bytes or object answers: rdFrame names them (msg and data of recvmsg() are bytes, else NOT THE SHAPE).
  Allowed: recvmsg() is documented to give bytes.
- tracker, line objects with a startswith() of their own: named in rsFrame. Allowed: a file opened with 'rb' gives bytes.

## Limits
- Not named: `{0:n}` in recvfds() follows the locale; behind setlocale() with grouping a length of 1000 or more has separators.
- Named, fine: a list as the size of recvfds(); rtype as float, tuple, list or dict in the JSON format (json accepts 1.5 and
  [1]; no caller passes them); another mapping in _rebuild_partial(); an endless loop of _serve().

## Possible CPython points (code of resource_tracker.py and resource_sharer.py is the same on main today)
- `_teardown_dead_process` (:217) calls os.close(self._fd) outside a try. When the descriptor was closed by other code, write
  and close both give EBADF, _fd stays, and each later register() raises OSError again. Run with stand-ins for os, twice.
- `main` of the tracker: the exit code 3 (bad line) is overwritten by 1 or 2 when names are left at the end. Run with stand-ins;
  may be intended.
- `_ResourceSharer.stop(timeout)` when the thread does not end in time: `_listener` becomes None, and `_serve` would then loop
  on AttributeError. From reading only, not run.
- `_ResourceSharer.stop`: when one close() raises, the later ones are not called and the cache is not cleared. Reading only.
- Issue searches (read only, four short ones) showed no report of these; that is weak evidence.
- main has changed reduction.py (ack only on macOS) and ShareableList.__init__ (size in bytes): rows to redo at a later repin.

## Not checked
- No lake, lean, audit or difftest was run; that the proofs build is taken from the author.
- Verdicts are from reading. Run on 3.15.2: _reduce_partial, _send, _decode_message, main, register with EBADF.
- Helper lemmas of older modules (Ut, Sl, Cp, Cs) were read only where these rows use them, and not all of them.
- spawn, forkserver and the popen modules (another reviewer).
