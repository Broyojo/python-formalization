# revBV: tabnanny (18), pyclbr (16), multiprocessing/pool results (14)

Runs: one short script on python3 3.15.2 over ssh, no temporary files, no process pool.

## Defects (HOLLOW)
- tabnanny-whitespace, indent_level: tabsize < -2**63 has the IndexError "cannot fit 'int' into an index-sized integer". PlaceOf/rangeX always says "tuple index out of range". The generator has 2**64, not -2**64.
- pyclbr-readmodule, _readmodule: a bytes name is NOT THE SHAPE; the statement claims a TypeError for it, the proposition has none. `word` in the difftest leaves bytes out.
- mppool-map-result, MapResult._set: excObj is V.list [names, text], so the plain list [["a"], "b"] is taken for an exception. One encoding for two kinds of object; the generator does not reach it.

## Limits that the English lacks (rows stay FAITHFUL)
- tabnanny-check: "str() of a float that errprint gets is a call of the outside, whose text is not computed."
- tabnanny-check / tabnanny-tokens: "str() of a NannyNag, the repr of the three arguments that Exception.__new__ keeps, is not said; its text in the model is empty."
- mppool-apply-result, mppool-imap-iterator: "a value that is raised and is a list of a list of texts and a text is not told from an exception." (The same encoding; no worker gives such a failure.)
- pyclbr-main: "sorted gets the values as a list", where the call has the view of the dict.
- tabnanny-check: the limit on bytes as file name looks superfluous: the generator gives b"a b" and b"a.py", and ReprV has a case for them. Drop it, if the difftest agrees.

## Narrowed generators
- pyclbr: bytes-like module dict or children, a sequence there beside an object name, unnumbered dicts, the overflow text: all written in bwFrame or in the notes; none is a common case (the values are dicts).
- pyclbr: the order of == is the harness naming a reflected comparison, list(it) for sorted likewise; both only change how a call is written.
- pyclbr: NOT written: bytes and bytearray as module name (above).
- tabnanny: no float and no container as level, lineno, or first member: written. pool: index and number_left, chunksize, length, pieces that are objects: written; dict and bytes pieces are kept out by the generator but the law is right for them (run: bytes give ints, a dict its keys).

## Citations
- bugs/textlibs-pyclbr-dotted-base-dropped.yaml says :200-211 and "as at :212-213"; the branch is Lib/pyclbr.py:201-206, the append of a plain text :207-208. Bw/Wrong.lean:291 says :205-211, should be :205-206.
- tabnanny-tokens: "constants are asked in the order NEWLINE, INDENT, ..." is the order of the comparisons; the body loads them once before the loop, INDENT first (:281-284). Only visible if tokenize changes during the loop.

## Patterns
- The laws are the steps of the body with the failure paths; the computed parts (Bump, SumBy, LastDot, LastTwo, Times, Pieces) have a specification of their own.
- The comments' theorems (equal/less hold for all tab sizes >= 1) are not stated; no row needs them, but they would be the strongest property of this file.
- Tokens are plain tuples in the difftest, never a TokenInfo; the body only unpacks them, so nothing differs.
- FAITHFUL for visit_ClassDef rests on pyclbr-browser (proven), which states the dropped base; pyclbr-base-kept is the refuted promise.

## Not checked line by line
- The shared helpers below ReprN, StrM, Fmt, HashK, StoreBy, SameKey, UnpackAt, PickAt, SliceOf, lowered: read by definition or by name, not their proofs.
- The proofs (tn, bw, mp tactics), the decide +kernel refutations, P.World and the older difftest modules. No Lean and no difftest was run.
- The brief also names RemoteTraceback, ExceptionWithTraceback and rebuild_exc; they are plain `todo` without an entry and not among the 48 rows.
