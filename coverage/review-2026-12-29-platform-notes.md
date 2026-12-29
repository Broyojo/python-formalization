# revBJ: 31 rows, 29 FAITHFUL, 2 HOLLOW (libc_ver, platform.__getattr__); no counted row withdrawn

## Limits that the English lacks
- platform-getattr (HOLLOW): "repr of the name is nested at most 8 deep." Also "A repr() that gives an instance of a subclass of str has the mark of a missing shape."
- platform-libc-ver (HOLLOW): "lib is a str, a number, None or a container, and no instance of a subclass of str." Better: read the text of lib with textIn, and put such a lib in OLD of the generator.
- platform-libc-ver: "bytes as the answer of confstr have the mark of a missing shape" ('a container' says it badly).
- platform-parsing: "_comparable_version is a new list" is not in the proposition: a V.list has no identity. Say "that the list is new is not said by the law", or drop 'new'. I kept the row, since the law changes no state and a function of the frame cannot remember a list.
- platform-python-parts: 'a new tuple' for python_build is the same case.
- all platform entries: "A list whose first member is a class or function that stands for bytes or a made object is read as that" (imaplib and ftplib have it), and "an instance of a subclass of str, bytes or tuple is an object, whose methods are asked".
- platform-libc-ver-lib-glibc and -threads: source is 158-174, the lines at fault are 232-237 and 238-244.

## Limits that I accepted
- == of two containers, digits of another script in versions, parts beyond ASCII for int(): none is a common case.
- uname() and _sys_version() as outside calls for their wrappers: the entries say it, and the wrappers have nothing else.
- os.environ as a dict of its pairs: the real one is a mapping, but dict(os.environ, LC_ALL='C') has the same pairs.

## Counted rows on changed helpers
- Read in the diff fcb37f83..HEAD of next19land, which differs from next19 in these directories only by the number of turns in Xr/Diff.lean: IMAP4.__init__, poplib _putcmd, the key functions of shelve (textAs, bytesAs), the __init__ functions of xmlrpc. All hold: the codec names agree with Objects/unicodeobject.c:3523-3566, :3592-3625, :3849-3885, and the marks of new dicts are set where the source has `= {}`.

## Run on 3.15.2 (short scripts, stand-in objects, no file and no network)
- libc_ver on 12 byte texts with chunks of 16384, 3 and 1; lib as a subclass of str; versions; _norm_version with 18 pairs; system_alias with 13 triples; __getattr__ with a nested list; architecture with four answers; putline with 11 codec names; storlines with 9 last members; mlsd with sigma and a late line.
- int() of a text with U+001C is a ValueError in ASCII texts, as blankB has it.

## Not checked line by line
- The proofs of the _iff lemmas and the build; no Lean and no difftest was run.
- Helpers taken as reviewed: unicodeRepr, bytesRepr, cutUtf8, the lower-case tables, isCased, isDecimalDigit, toUtf8, codedBy, pctOne, JoinAt'.
- Of the counted rows only what the diff touches. ServersWrong and DispatchWrong only by diff.
- The unchanged parts of the laws of retrlines, storlines, _connect and select.
- The difftest: read for reach, not run; its older imports only by diff.

## Patterns
- Each law is an iff with its mirror, so a wrong function passes only where the mirror is wrong. Both HOLLOW rows are at inputs that the generator does not have and the entry does not name.
- Limits that the older entries carry (repr depth, subclass of str) were not copied into the new entries. A scan of new entries for reprN without 'nested at most 8 deep' would find the rest.
- `x = st "..."` on a V in a law is not Python's == for an object: cmpM or textIn is needed, or a limit.
