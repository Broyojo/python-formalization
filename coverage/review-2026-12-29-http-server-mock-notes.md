# revBB: notes

## Counted mock rows
No counted row of the changed Ut files is known to fail now. Read: the whole diff main..HEAD of Ut, and _extract_mock_name (cut at 80 bytes, a str subclass in join; mockName_wrong5, 6).

## Patterns
- b"" as a truth value. V.tru says true for every `.cons`; utFrame says bytes are known by identity, hsFrame that they are values. One decision settles 7 HOLLOW rows of server.py: a TruthB, or one sentence. As end_headers, send_error and part of send_response_only need an object whose own `!=` answers b"", they are the thin ones.
- The pair (bytes, "x") and b"x" are one value of the model.
- "Unhashable" is a property of an object that Kinds does not have (get_original).

## Limits that the English lacks (entry id: sentence to add)
- http-server-head: "the members of _headers_buffer are bytes or bytearrays, no other object with a buffer and no instance of a subclass."
- http-server-head: "responses[code] is a tuple, a list, a text or an object, no bytes."
- http-server-texts: "the ints of time.localtime have fewer than 4300 digits."
- http-server-texts: "client_address is no bytes object" (an abstract Unix socket gives one).
- http-server-texts: "the difftest gives log_request no bytes and no tuple as code" (harmless: str() is asked).
- hsFrame + utFrame: they contradict each other on bytes; say which holds, and what the truth of b"" is.
- unittest-mock-patch-wrap, patch-dict-wrap, patch-run: "a tuple of the class bytes or bytearray and a text is not in the model: it stands for the bytes object." Run on 3.15.2: TEST_PREFIX = (bytes, "te") says 'tuple for startswith must only contain str, not type', the law has the text for bytes; attribute = (bytes, "m") says 'tuple', the law 'bytes'. I took this as a missing limit, not as HOLLOW, because the entries say that such a value is bytes. By the strictest reading _patch.decorate_class, _patch_dict.decorate_class and _patch.__exit__ would be HOLLOW.
- unittest-mock-patch-run: "create, is_started and is_local are no bytes values" (b"" in the form of a value is taken as true).
- unittest-mock-patch-run: "cannot use '<type>' as a dict key" is written with %T (Objects/dictobject.c, dict_unhashable_type), so a class of another module has its module before it; the model uses the short name. Read in the source, not run.

## Not checked line by line
- The proofs of the `_iff` theorems and the worlds of the `_wrong` theorems (names and statements read only).
- Hs/Diff.lean, Ut/Diff.lean and the shared harness of the difftests beyond the changed cases.
- isSpace, lower, repr and cutUtf8.
- No Lean, no audit and no difftest was run; "proven" is read from the registry.
