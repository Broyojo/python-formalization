Review F, 73 rows: 72 FAITHFUL, 1 HOLLOW (bufferedio.c:1801 _bufferedreader_read_generic).

Sentences that the English lacks
- asynciofut-ctask-step, -handle, -wakeup, -error-soon: "The __context__ that a new exception gets while another is handled is not modelled."
- asynciofut-ctask-handle, -wakeup: "The task put in or taken from awaited_by is of a class with the default __hash__."
- asynciofut-ctask-start: "The arguments coro and context are not themselves Futures or Tasks." (the model's type for them has none)
- asynciofut-ctask-fields: "Deleting _log_destroy_pending is not covered."
- asynciofut-ctask-wakeup: "The argument is an object that came from a callback; None is not covered."
- asynciofut-ctask-const: "The module repr function returns a str."
- bytecode-send-gen, bytecode-for-iter-gen: "INSTRUCTION_SIZE + oparg is at most 65535 (an assert in SEND_GEN; for FOR_ITER_GEN the specializer asks oparg <= SHRT_MAX, specialize.c:2733)." return_offset is a uint16_t in C and a Nat in the model; no compiled program reaches the difference.
- bytecode-call-alloc-init: "The class's shared keys lose one usable entry"; it is in the statement (withInstance), not in the English.
- calstat-statistics-decimal-sqrt-nearest: "The result is compared as a number; its exponent (0.5 or 0.50) is not stated." Clause (4) holds in the exponent range of (1) only, as the Lean says; outside it (1, -10**1000040) gives 1E-1000026 on 3.15.2.
- pygrammar-peg-format-spec-constant: "The bytes of the token are valid UTF-8" (the tokenizer guarantees it; the model's decoder replaces, C raises).

The three dropped inputs
(a) bytecode_pushframe, generator dropped while suspended, with a finally that prints. CPython runs the finally when the last reference goes. No statement on the 11 rows speaks of dropping an object: each is about the state after one instruction. The entries say it through framePushNote. Not HOLLOW.
(b) asyncio_cfuture, waiter whose __hash__ discards the first waiter. By the source (_asynciomodule.c:584-586) a NULL goes to PySet_Add; not run. asynciofut-cawait claims nothing for such a hash and its notes say so. Not HOLLOW.
(c) asyncio_ctask, __del__ of a Task made by __new__ only. By the source (:2898) an attribute of a NULL loop is read when _log_destroy_pending is true; not run. The proposition formally has loop = none, the notes of asynciofut-ctask-finalize say that nothing is claimed there. Written limit, unusual input. Not HOLLOW, but better a hypothesis in the proposition.
(b) and (c) are possible memory-safety problems.

Patterns
- A law "a prefix of the stream, shorter only if ..." does not say when a read stops or how many raw calls it makes (the HOLLOW row). read() at :992 is pinned by equality to the model of read_generic, so it inherits the gap in English only.
- The bytecode rows are equations of the whole state, so they do not depend on generic FOR_ITER, LOAD_ATTR or CALL being opaque.
- overlap: the binary64 value is fixed only by equality with the mirrored body; the ordered-field law is what is not a copy.

Run on 3.15.2: read(5) with raw answers 2 bytes, None, 6 bytes (b'ab', 2 raw calls); writerow with a str subclass with __float__ under six styles; _decimal_sqrt_of_frac on zero, signs, m = 0; three format specs (raw, plain, bad escape).

Not checked line by line
- Proof scripts; that entries are proven was taken from coverage/registry.tsv, not from a build.
- CTaskWrong.lean bodies; CValIter.lean (grep only); BufC.lean helpers outside the paths of the 8 rows.
- _csv.c: the older entries (round-trip, write-result, field-raises, str-raises, writer-iter-fails): only their ids and status; the two writerow entries were read.
- statistics: NDOverlapExact's proposition (English and the model body only); decNextPlus, decNextMinus, decRound.
- action_helpers: the escape decoder itself (decodeUnicodeEscape) and parseString.
