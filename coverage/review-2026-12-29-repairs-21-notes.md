# Notes, reviewer BR (branch next21land)

## Sentences to add
- webbrowser (webFrame) and platform (hostFrame): "A key of a dict that is an object, or an instance of a subclass of str, has no hash or == of its own." The frames say now that == with an object is asked, which is not so for the keys of a dict.
- sax-generator: "`in` of a list, a tuple, a dict or a float that a replace gave is not modelled"; sax-escape: add "or a float" to its sentence. Better: mend Holds; for a float it is the TypeError of None and numbers.
- sax-generator: "[] of a float is asked", or mend itemOf (Xr/Multi.lean:112) with fltOf. The same helper is behind _synthesize(...)[1] and _browsers[...][1] in webbrowser-standard.
- xmlrpc-dispatcher, xmlrpc-request-handler, xmlrpc-servers: "a float is an object", or numbers by value in cmpM (Xr/Values.lean). cmpM is the shared helper: every user with a float beside an int has it.
- xmlrpc-request-handler: the limits "rpc_paths that are a dict or bytes" and "a path that is an object in rpc_paths that are a text" are out of date, InAt has them now; a tuple with an object, a list, a dict or a bytearray as path in a dict still has the mark.
- webbrowser-unix: raise_opts that is a text, a dict or a float is outside by the limit; no common case.

## Limits looked at
- The text of a float (sax-generator): only as the name of a tag or attribute, a prefix or uri, an encoding, a target or data. A float in characters() or as an attribute value has no text in CPython either: a TypeError and an AttributeError, both in the law. Callers write str(x) first. No common case is lost.
- The split of an object gives texts (hostFrame): os and subprocess give str, so no common case is lost.
- __rmod__ of a subclass of str, the length hint of an iterable, a wmi key by its text: rare.

## Counted rows (Part 2)
- No statement was narrowed for a common case. ftplib, imaplib-open, shelve-*, platform-*, webbrowser-x-browsers and the four other sax entries: the changed definitions and English agree with the source as far as read.
- platform-uname (os.uname missing or no true value) and x-browsers (kfm, or konqueror, before epiphany) agree with the source.
- intE: characters below 128 stay, 28 to 31 are no blanks, from 128 on by the tables; the message has the text as given. Agrees with CPython.
- V.truth and kindOf match a dict whose first member is a mark; a real dict has pairs there, so nothing else is caught.
- The two xmlrpc rows were wrong before this change too; the removed words "a float equal to an int" were the last hint of it.

## Run on 3.15.2 (stand-ins only, no browser)
- the float, dict, bytes and own == cases of verdicts.tsv; 35 values of int() through _invoke; the CPython side only, the Lean side is by reading.

## Not checked line by line
- the proofs, the build, the audit; the instances of the *_wrong theorems; no Lean and no difftest was run.
- the tables of gettyperecord; reprV, cutUtf8, utf8Decode; pick; the shared generators.
- the whole laws of the counted rows: only the diff and the helpers that changed. Users of cmpM and itemOf outside of Sx, Xs and Pm were not searched for floats.

## Pattern
- fltV was taught to truth, kind, keys, int() and `in`, but not to cmpM, itemOf and Holds. A search for "numOf" beside "kindOf" in the shared helpers finds the rest.
