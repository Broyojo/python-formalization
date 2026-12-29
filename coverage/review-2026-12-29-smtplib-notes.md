# revBA: Lib/smtplib.py, 47 rows: 39 FAITHFUL, 8 HOLLOW

## Checked on 3.15.2 (stand-in socket)
- send(str subclass) encodes; data(memoryview) and data(array) send; login with esmtp_features 'auth' gives the 'string indices' text.
- sendmail with own rcpt: [(1,), (True,)] is one key and data() is called; stock rcpt with a str subclass without hash is a TypeError.
- quoteaddr(tuple subclass with strip()) is '<a@b>'; with two members a TypeError of %.

## Limits that the English lacks
- smtplib-connect: "gethostbyname gives a text" (only getfqdn and the argument of int() are named; the law gives NOT THE SHAPE else). Not counted as HOLLOW: the function of socket gives nothing else.
- smtplib-text, smtplib-commands: "an instance of a subclass of bytes is taken as the bytes in it". As an object it would get the wrong TypeError text, and in ehlo the AssertionError.
- smtplib-send: when getaddresses([from_addr]) gives an empty list, send_message is IndexError 'list index out of range'; the law has it, the English does not.
- smtplib-commands: if data() keeps its model, "a message that has the buffer interface without being bytes or a bytearray is out of scope".
- smtplib-send: if sendmail keeps its model, "an address whose hash() raises, and tuples that are equal without being the same, are out of scope".
- smtplib-text, smtplib-commands: if quoteaddr keeps its model, "an object of a subclass of tuple that has strip() is out of scope".

## Citations
- The entries' ranges are right. File headers are not those of 3.15.2: Auth.lean (:641-816, is :623-807), Cmds.lean (:441-639, is :442-621), Send.lean (:818-989, is :809-988).

## Patterns
- Kinds is used where isinstance(x, str) decides in data and sendmail, but not in send.
- d[k] on a plain value: Ut has noKeyX with the text for a str; Sl/Auth.lean itemGet uses notSubX. ItemGet in send_message is safe, as get_all fails first.
- Difftest: send gets no str subclass, data no memoryview, login no str as esmtp_features, sendmail no address that cannot be hashed other than list, dict, bytearray.

## Not checked line by line
- Proof scripts, and that the build passes (a gate runs it); the wrong-function theorems were read for what they refuse only.
- unicodeLower, unicodeUpper, isSpace, cutUtf8, ConcatAt and the attribute texts of Ut, taken as reviewed.
