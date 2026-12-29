# IMAP4.recent to IMAP4.xatom (imaplib.py:471-1106)

## Sentences to add
- imaplib-verbs, imaplib-session (cures uid, xatom, select, enable, starttls): "An object as a key of a dict, or as a name that is looked up in one, is equal to no other one and to no text, but for an instance of a subclass of str, which has the == and the hash of its text."
- imaplib-lookups, imaplib-session (cures recent, login, authenticate): the same sentence, with "so a float as a key is not the int -1"; and "A KeyError has the key as its argument, which the state shows as 'the missing key'; its text is empty here" (imaplib-command and imaplib-answer have it).
- all three: "a float is an object, whose methods are asked" (only imaplib-dates and one other entry say it).
- imaplib-session: "what a call puts in the place of untagged_responses is a dict" (else the mark of a missing shape in select; imaplib-command has it).
- imaplib-session: the repr limit of 8 levels holds for the user of _CRAM_MD5_AUTH and for self.state in the error of uid too; format() of a user or a digest that is an object gives a text.
- imaplib-verbs: "self.literal is new bytes" is not true for exact bytes without an end of a line to change: re.sub gives the same object back (run: `m.literal is msg` is True). The proposition says nothing of identity. Write "is bytes:". "a message that is no bytes" should be "neither bytes nor an object with a buffer".

## The removed difftest case
- A str subclass as command name in uid / xatom: with the inherited upper() the result is an exact str, which the model covers. It is only the lookup of what an own upper() gives that differs.

## Checked by running (3.15.2, stand-in for _simple_command)
- odd commands for uid and xatom, wrong numbers of arguments, odd messages for append, capabilities of nine kinds, answers that do not unpack, data of login of nine kinds, users and passwords of CRAM-MD5, select. All as the model reads, but for the differences in verdicts.tsv.

## Not checked line by line
- The proofs (the iff theorems) and the bodies of Time2Internaldate, _set_quote and others that are called here (rows of other entries).
- The case table UnicodeObj.toUpperFull, utf8Decode, unicodeRepr, bytesRepr: taken as reviewed elsewhere.
- hashAs for an object whose hash raises: read, not run.
- No Lean and no difftest was run. The generator has no bytearray as a name for uid and xatom; I ran it by hand and the text agrees.

## Patterns
- Limits are written in imaplib-command and only partly taken over by the entries that use the same helpers (findIn, lastItem, noKey).
