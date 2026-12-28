# Review D: notes

## Limits that the English lacks
- asynciofut-val-set: "Reading `__traceback__` of an object that is no exception runs no code that raises." Run: a property that raises KeyError lets the KeyError out, with the future pending and the object stored.
- asynciofut-cval-outcome: "result() is not called while another exception is handled: raising then sets `__context__`, which is not stated."
- asynciofut-cval-init-add: "What `_asyncio_awaited_by` holds after `__init__` is not in the model."
- asynciofut-cval-attrs: "`_source_traceback` is only None or not None here." Better: state the object (HOLLOW row).
- typeobj-copydata-exact: the limit on overlap should name the contiguous case too: "the two buffers do not overlap" (a memcpy).
- textlibs-csv-writerow-mixed: "A str subclass has no `__index__`, `__int__` or `__float__`", or a number flag in the model (HOLLOW rows).
- pyio-buffered-readinto-loop: "raw.readinto either stores as many bytes as it says, or gives a number and stores none."
- pickletools-main-cli, importsys-pycompile-main-cli: "The description of the parser, and '+' in its usage line, are not in the model" (it writes '+' as '*').

## Answers to the questions asked
- Enum, duplicate names: said ("distinct plain names"). A second line with the same name is a TypeError in CPython.
- PyByteArray_AsString, 2^40: the rule is in the test only. The statement has a free Bool for "out of memory" and is untouched.
- `del b[:k]` on a bytearray: if its resize runs out of memory, ob_start is moved back by k although it was already reset (bytearrayobject.c:226-258, :649). The entry's notes say it; not developed.

## Patterns
- A returned or stored object as Unit or Bool: extract_stack in the C future (two rows). The two zipimport loaders had this fault and now state the object.
- The branch for the common caller left out: Task in future_schedule_callbacks.
- A type split by "is a str" where the C code asks another question first: PyNumber_Check in csv.
- `X = mirror` is often proven through a uniqueness theorem (pickletools, py_compile, random, macOS bypass). Those statements follow the body step by step but were rewritten as outcomes; good.

## Checks run on 3.15.2
Operator messages (names of 99 bytes and more, divided characters), Future.set_exception, csv.writer quoting, float.fromhex (34 calls), macOS bypass (17 calls), names in an Enum body, messages of cache_from_source.

## Not checked line by line
- All Lean proofs, and that the build passes (another gate runs it).
- CValWrong.lean and CReg's refutations: by name and notes only.
- Older entries that rows also name and an earlier review accepted: corelibs-operator-binary-dispatch, -inplace-fallback, -rich-compare*, importsys-cache-roundtrip*, importsys-zip-get-data-*, set-iter-order, datetime-zoneinfo-load-data-values, rand-parse-args.
- The argparse mirror (Cli/Argparse.lean): read against my knowledge of argparse, not against each cited line.
- Difftests: neither run nor read.
