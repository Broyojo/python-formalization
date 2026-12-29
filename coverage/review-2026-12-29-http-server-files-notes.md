# Notes (39 rows: http/server 30, smtplib 8, mock 1)

Limits the English lacks (either sentence, or state the case)
- http-server-log: "%d of an object that is a float or has __index__ or __int__ is out of scope."
- http-server-log: "translate() of a requestline that is an object gives a text."
- http-server-simple: "names from lower() that are objects are equal when they are the same object; a float is an object."
- http-server-send-head: "os.fstat gives no text."
- http-server-functions: "pwd.getpwnam and the members of pwd.getpwall() are no texts."
- unittest-mock-patch-run: "a name that is a tuple has only texts in it, or equal members are of the same type; a float is a key by identity."
- http-server-error (not decisive): responses as a text is IndexError in 3.15.2, a TypeError in the law. "responses[code] is a tuple of two" is read as excluding it; "responses is no text" would be clearer.

Patterns
- One helper, ItemGet (Sl/Auth.lean) with noKeyX (Ut/DictPatch.lean), was mended for a text key (login) and is now used with int keys in Hs/Serve.lean and Hs/Page.lean. The text of a str indexed by an int is wrong there. One more case in ItemGet mends nobody_uid and send_head. First (Hs/Handler.lean) handles texts itself and is right.
- sameIn (Sl/Send.lean) was written for sendmail only; ownItem (Ut/PatchEnter.lean) still uses sameV.
- slFrame names keys by identity; hsFrame, hfFrame and utFrame do not.

Narrowed generators
- http_server: a tuple (bytes, "x") as responses[code] is no longer made there. Since bytes are rawV, the tuple and b"x" are two values, and the law for a tuple holds. No difference.
- smtplib: iterated option objects give no tuples or odd addresses. The law asks lower() of a tuple as an outside call; the frame says so, and lists and tuples of addresses still have the odd ones. No difference found.

Counted rows on the changed helpers
- Diff 1eeb63c7..mend18 of Ut, Sl, Hs read (lines cut at 1500 characters). No counted row found that no longer holds, so no line for one. No bytes encoded as a tuple is left in Ut, Sl, Hs. Not checked row by row.

Not checked line by line
- The proofs of the _iff theorems and the `by decide` of the wrong functions (names, comments and worlds read only).
- The unchanged parts of getreply, ehlo, auth, starttls, and of _patch.__enter__ and __exit__.
- The C citations of unittest-mock-patch-run.
- No Lean and no difftest was run. The interpreter runs are 50 stand-in calls on 3.15.2; "proven" is taken from coverage/registry.tsv.
