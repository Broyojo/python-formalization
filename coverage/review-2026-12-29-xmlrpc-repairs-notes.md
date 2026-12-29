# revAT: 73 rows, 67 FAITHFUL, 6 HOLLOW

## The six HOLLOW rows: marks of a missing shape that the entry does not mention
All six are known differences for unusual objects; the computed parts and the order of calls are right. One sentence per entry repairs each.
- xmlrpc-server-html (docroutine, docserver, generate_html_documentation): "str() of an object that gives an instance of a subclass of str has the mark of a missing shape."
- xmlrpc-server-html (markup): "An object as text that is no str, for which CPython has a TypeError, has the mark of a missing shape." Better: state the TypeError; the English says it now.
- xmlrpc-unmarshaller-ends (end_dateTime) and xmlrpc-unmarshaller (end_dispatch, by the same law): the first sentence.
  Unmarshaller.end gives the handler a joined text, so it is not touched.
If the caller takes these marks as notes, as the review of 2026-12-29 did, all 73 rows pass.

## Limits that the English lacks (no verdict rests on them)
- xmlrpc-unmarshaller-ends: "end_value calls the end_string of this class; one of a subclass is not said."
- xmlrpc-marshaller: "dump_instance calls the dump_struct of this class; one of a subclass is not said."
- xmlrpc-server-html: "Two bound methods of the same function and object are equal in CPython, and one key of the dict of docserver; here they are two." (follows from the limit on objects, but is the one case that a real server can meet: a method registered under two names)
- The server entries have no wrong-function theorem with the uncut name, as client.py has (Xr/UncutWrong.lean); the iff excludes it.

## Checked on 3.15.2
- The AttributeError with a class name of 99 bytes, a two-byte character and two more letters, for 70 calls over all three files: all cut to 99 bytes. Transport.send_content was not reached so (encode_threshold is a class attribute), and do_POST was not run.
- markup against a separate program written from Finds, Match, Takes and Longest: 300000 random texts, no difference
  (superscript and Arabic digits, combining characters, \x1f, \x85, U+200B, circled digits).
- The truth of cl is asked once in docroutine. The six marks above.

## Not checked line by line
- Proofs, and whether the branch builds. No Lean and no difftest was run.
- Transport, SafeTransport, MultiCallIterator, GzipDecodedResponse and the mended rows of server.py: only the diff, the attribute
  lookups and the entries; their laws rest on the reviews of 2026-12-29.
- Read in full against the source: the Marshaller and Unmarshaller laws, DateTime, Binary, the two __repr__, ExpatParser, Gz/File.lean's bodies.
- gz-law-back and gz-back-all: not read again; Gz/Laws.lean is not in the diff.
- The JSON side of the difftests (Xs/Diff.lean, Xr/Diff.lean, Gz/Diff.lean) beyond the changed lines.

## Patterns
- Limits are still copied from entry to entry by hand, and the newest entry misses one that five others have.
- badShape is found by grep in every definition that a law uses; each one needs a sentence in each entry that uses it.
