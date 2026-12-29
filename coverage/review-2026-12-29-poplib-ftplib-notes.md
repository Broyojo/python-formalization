# revAZ: Lib/poplib.py (31), Lib/ftplib.py (33)

poplib 27 FAITHFUL, 4 HOLLOW; ftplib 22 FAITHFUL, 11 HOLLOW. Differences marked "(run)" were seen on 3.15.2.

## Sentences to add
- ftplib-replies, -commands, -login, -parsers: "an object as a key of a dict or a member of a set is equal to no other one, to no number and to no text, but for an instance of a subclass of str, which has the == and the hash of its text". Fixes sanitize, getresp, abort, delete, and half of login, rename, makepasv, transfercmd, parse229 and putline.
- all seven entries: "a KeyError has its key in the state under 'the missing key' and an empty text". Fixes stat, and the other half of rename, makepasv, transfercmd, parse229, login.
- poplib-connection: "a tuple with other members than None and texts has the mark of a missing shape where it is hashed" (capa).
- poplib entries: the present sentence says "equal to no other one and to no text"; say "to no number" too (1.0 for the key 1 in stat).
- poplib-connection: ENOTCONN is 107, as on Linux; SHUT_RDWR is 2.
- poplib-commands: the pattern is that of the class; self.timestamp is not looked at (or read it, as self.encoding is).
- ftplib-parsers: "'' when no quotation mark is there" is not exact: '' unless ' "' stands right behind 257 ('257  "a"' gives ''). The proposition is right.
- all: __str__ and __repr__ of an object that give an instance of a subclass of str have the mark of a missing shape (IsText). Not counted as HOLLOW, as in earlier reviews of this frame.

## Changes of the model
- encodeL: for an object ask ".encode" before self.encoding is read. readTo: ask ".readline" before maxline + 1.
- coded (_putcmd, apop): for a value that is no text, only 'UTF-8' and other good names give 'encoding without a string argument'.

## Citations in comments
- Ft/Base.lean: attributes of the class ":104-115" are at :98-107; the exceptions ":62-66" at :57-61.

## Not checked line by line
- proofs of the _iff lemmas; most wrong-function theorems were read by their docstring only.
- the older frame: AnyEq, CutAtN, unicodeRepr, bytesRepr, cutUtf8, utf8EncodeChar, forNext, TakeN.
- the difftests: ftplib generator read in part, poplib only by search; neither was run.

## Patterns
- Every law is an iff with its mirror; values (words, numbers, stamp, size, address, name) are fixed by parts of the text, not by the search.
- Neighbours differ: each command has its own conjunct with its word and its kind of answer.
- The HOLLOW rows are odd objects or missing limits; no common call was found wrong.
