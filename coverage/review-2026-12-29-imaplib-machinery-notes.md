# Lib/imaplib.py below 471 and above 1100: 46 rows, 43 FAITHFUL, 3 HOLLOW

## HOLLOW
- IMAP4._get_response: patterns of the module are names in an opaque call.
- Idler.__enter__: `_tag` read before `tagged_commands`; `_tag` read again for the KeyError (t1.py, cases 1 and 2).
- IMAP4_SSL._create_socket: for an object the host is read before wrap_socket is looked up (t2.py).

## Limits that the English lacks (sentence to add)
- imaplib-command, imaplib-answer: "self.error, self.abort, self.readonly and self._responsetimeout are the classes of IMAP4."
- all entries: "A list whose first member is a class or function that stands for bytes or a made object is read as that."
- all entries: "An exception is known by the names of its classes, so that a class error of another module counts as IMAP4.error."
- imaplib-authenticator, imaplib-dates: "An instance of a subclass of str, bytes or tuple is an object, whose methods are asked."
- imaplib-stream: "ssl_context and timeout of IMAP4_SSL are keyword-only."
- imaplib-idle: "What a finished burst does when it is asked again is not described."

## Not checked line by line
- The proofs (skimmed), long lines of the *Wrong.lean files, base helpers unicodeRepr and bytesRepr.
- No Lean build, audit or difftest was run; registration was read in Im/Entries.lean and TextLibs.lean.
- The interpreter checks (t1.py, t2.py, t3.py) cover quoting, _new_tag, dates, encode, __enter__, _create_socket. The rest is by reading.

## Patterns
- `f(← im "x")` in a helper reads the argument before the object that the method belongs to. Harmless for a local, wrong for a second attribute of self.
- attrFirst covers known values only; an object goes to `call` after its arguments.
- `noKey (← idl ..)` reads an attribute again where Python keeps the key.

## CPython
- Internaldate2tuple raises KeyError for the month Foo; the docstring says None for a wrong format.
- Idler.__enter__ adds the duration outside its try: Idler(imap, 'x') leaves _idle_capture True.
