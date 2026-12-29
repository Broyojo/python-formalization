# revBD: 35 rows, 34 FAITHFUL, 1 HOLLOW; and 1 counted row (IMAP4.select) HOLLOW

## A new dict in the place of an old one (HOLLOW: _connect, select)
- The state now says which dict stands under a name ("the dict self.x"). Sv/Shelf.lean sets this mark to "a new dict" for the body's own `self.cache = {}`; Im/Calls.lean (select) and Im/Open.lean (_connect) put `{}` and leave the mark.
- select: after the body the state says the same dict as before, the English a new one. Run: 3.15.2 leaves the old dict with its pairs. `.clear()` passes.
- Fix for both: the mark, one wrong function each. IMAP4.__init__ has the limit; funcs and dispatchers of xmlrpc/server.py too.

## The dict that is loaded before the hash
- Read against the source for _command, _append_untagged (local ur), _check_bye, _get_tagged_response, _untagged_response (in, then pop, which does not hash for an empty dict, dictobject.c:3289), _new_tag, _refresh_capabilities, select, uid, xatom, _log, print_log, Idler.__enter__; register_function, system_methodHelp, _dispatch, the three of MultiPathXMLRPCServer, generate_html_documentation; the cache of shelve. In each the dict is loaded before the key is hashed, and loaded again by the next expression. Holds.

## shelve.Shelf({})
- Not a common case left out: the laws hold for a plain dict too, and fix each operation, its arguments, its order and what its answer or error becomes. What `[]` or `in` of a dict gives is the dict's own, not shelve's. No wrong function was found that differs for a plain dict only.
- Better in the three entries: "For a plain dict the law says which of its operations are asked and what becomes of their answers; that d[k] gives what was stored is a matter of dict."

## Sentences to add
- shelve-read, shelve-write, shelve-kinds, xmlrpc-datetime, xmlrpc-marshaller: "A list whose first member is a class or function that stands for bytes or a made object is read as that." (imaplib has it. A list [int, 5] as a member of a time tuple is 'not list' in 3.15.2. Such a list has no value of its own in the model, so I took this as a missing limit and not as a difference.)
- shelve-read: "That __iter__, __len__, __getitem__, __setitem__, __delitem__ and keys of _ClosedDict are this function is checked by the difftest only."
- shelve-kinds: "`next` is the builtin, not a method of this name."
- shelve-*: "An exception is known by the names of its classes."

## Citations
- Entries: right. The headings in Sv/Shelf.lean are not those of 3.15.2 (the file has 266 lines): (:67-300) is :70-266, _ClosedDict (:67-76) is :70-78, __init__ (:85-107) is :88-106, (:109-124) is :108-121, (:126-150) is :123-144, (:152-185) is :149-174, (:187-201) is :176-189, (:204-243) is :192-228, (:246-300) is :231-266. I did not make rows HOLLOW for this.

## Not checked line by line
- The proofs, and that they build. No Lean and no difftest was run.
- Helpers taken as reviewed: utf8Decode, toUtf8/toAscii/codedBy, unpack, forNext, strN/fmt/reprN, cmpM, augM, lessM, starCall, ReadsLaw.
- Of the counted rows only the dict accesses, not the whole bodies. accept_encodings and docserver not at all.
- _iso8601_format and the other rows of the xmlrpc entries.

## Run on 3.15.2 (short script, no file, no network)
- shelve with a dict: unhashable, int, None, bytes, tuple and class keys, encoding None, one function only, serializer 0, sync with a growing cache, second close, closed shelf, BsdDbShelf.next with both next and __next__; _strftime with a DateTime; _mesg without write; __getattr__((5,)); select; _log with a hash that replaces the dict. All as the laws, but for select.
