# Notes: 38 rows of ftplib and poplib

## Limits that the English lacks
- ftplib-transfer (storlines, HOLLOW): "An object as the last member of a line in storlines has the mark of a missing shape; CPython asks it for its index and then for its buffer." Better: model it.
- ftplib-transfer (mlsd, HOLLOW): the sentence on the capital sigma is wrong. It should say "a line with a capital sigma before its first blank, in a name or in a value, has the mark of a missing shape". Better: lower the names with the final sigma rule and leave values alone.
- ftplib-transfer (mlsd, HOLLOW): "The list of lines is read once behind retrlines; a line that a kept callback adds during a yield is not seen."
- ftplib-tls: "In the text of an AttributeError the class of self is that of the state; where the state has none it is FTP, not FTP_TLS."
- ftplib-parsers: for parse257 "'' when no quotation mark is there" should be "'' when no blank and quotation mark stand right behind the code" (row not under review).
- ftplib-copy-test: "ftpcp raises error_proto without an argument; this is not told from error_proto('')."
- ftplib-copy-test: "Under -OO test.__doc__ is None; this is not said."

## Named limits that I accepted, but that are wide
- ftplib-replies: putline with another codec, also 'UTF-8' or 'utf8' for utf-8, has the mark.
- ftplib-connect: an __exit__ of the listening socket that hides an exception is not modelled; socket.socket gives None.

## Run on 3.15.2 (short scripts with stand-in objects, no connection)
- storlines with an object as last member, mlsd with sigma and with a late line: the two HOLLOW rows.
- As in the model: sendport, sendeprt, connect (timeout 0, port as text), auth (no context, protocol None), login, nlst, dir, _putcmd and apop with odd encodings.

## Not checked line by line
- The proofs of the _iff lemmas and the build; I ran no Lean and no difftest.
- The older frame below these files: CmpAt and AnyEq internals, unicodeRepr and bytesRepr, cutUtf8, the lower-case tables, forNext and TakeN.
- difftest/textlibs_poplib.py: only by search and its diff. Po/LinkWrong.lean and the unchanged part of Po/Wrong.lean: not read.
- Ft/TalkWrong.lean: read for the rows under review, not for the other functions.
- textlibs_ftplib.py: long lines were cut at 420 characters.

## Patterns
- Each law is an iff with its mirror, so a wrong function passes only where the mirror itself is wrong. Both HOLLOW rows are of this kind, at an input that the generator leaves out.
- The two generators drop these inputs (objects as last member; every line with a sigma). Only the second is said, and not exactly.
- The defaults are inside the laws, so the short calls are fixed.
- No constant body is among the 38; the shortest are transfercmd, prot_p and prot_c.
