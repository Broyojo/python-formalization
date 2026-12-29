# revAY: 41 rows, 34 FAITHFUL, 7 HOLLOW; and 3 counted rows of xmlrpc/client.py HOLLOW

## The helper intM (Xr/Values.lean:186)
- The change holds: a TypeError of `%d`, also of a subclass, becomes that of the text with the whole name of the type; ValueError and
  OverflowError go on (run with 14 kinds of members).
- No row stops holding because of it. But its last case, unchanged, writes kindOf for an object that the module has made:
  `_strftime((_datetime('x'),))` says `not xmlrpc.client.DateTime` in 3.15.2 and `not DateTime` in the law. This touches _strftime,
  DateTime.__init__ and Marshaller.dump_datetime (verdict lines added). One fix: wholeName for made objects, with "xmlrpc.client." in front,
  or the limit in xmlrpc-datetime and xmlrpc-marshaller: "The text for a DateTime or Binary as a member of a time tuple has the name without its module."

## Sentences to add
- imaplib-open (_connect): "What a call puts in the place of untagged_responses is a dict; the decode of an object gives a text; _encoding is 'ascii' or 'utf-8'."
- imaplib-open (__getattr__): "A tuple as attr with other members than None and texts has the mark of a missing shape."
- imaplib-log (_log, print_log): "_cmd_log is a dict, as _connect makes it, else the result has the mark of a missing shape; so has a tuple as _cmd_log_idx."
- imaplib-log (run): "A KeyError has the key as its argument, which the state shows as 'the missing key'; its text is empty here."
- imaplib-log (_dump_ur): "A dict is a value: a change of it by the format or repr of a member is not in the model."
- imaplib-log (_mesg): better a step for the look-up of write, as in sslSocket; else "write is looked up before its argument is made in CPython; here the call is one step after it."
- imaplib-buffer: "That _readbuf stays the same list when a piece is put behind it is not said."
- xmlrpc-marshaller: the statement does not say that dump_instance asks the dump_struct of a subclass; only the docstring and the law do.

## The authors' limits
- A slice of a dict (imaplib-buffer), secs*100 as a text and an endless print_log (imaplib-log) stand in the entries. None leaves out a common case:
  recv gives bytes, secs is a float or int, _cmd_log_len is 10.
- ENOTCONN as 107 stands there too; it is another number on macOS and Windows.

## Not in the difftest
- The generator has no tuple with a number for __getattr__, no list as _cmd_log and no untagged_responses that is no dict: the seven differences could not show.
- Whether a case of idlerEnter takes both attributes away I did not see; the Lean theorems enterI_wrong9 and 10 cover it.

## Checked by running (3.15.2, stand-in objects, no network)
- _mesg, __getattr__, _log, print_log, _dump_ur, _connect, read, readline, shutdown, starttls, run, _strftime, end_value, dump_instance, markup.

## Not checked line by line
- The proofs; ReadsLaw was read as a statement (Chain, Codes, Wired, the world), its proof was not.
- The unchanged bodies of the mended rows (login, authenticate, select, uid, xatom, recent, docroutine, docserver, generate): the diff, the limits
  and the main definitions; else they rest on the reviews of 2026-12-29.
- Helpers taken as reviewed: utf8Decode, bytesRepr, unicodeRepr, toUpperFull, toLowerFull, anyEq, isSpace.
- No Lean build and no difftest was run.

## Patterns
- Limits are still copied by hand: _connect and run miss sentences that imaplib-session has. Every definition with badShape or noKey needs its sentence in each entry that uses it.
- `call "m" [obj, args..]` after the arguments: the look-up of the method comes too late for an object. Mended in Stream and Calls, not in Log.
