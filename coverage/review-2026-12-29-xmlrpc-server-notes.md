# xmlrpc/server.py, 40 rows (branch next15land)

## One missing limit makes 11 rows HOLLOW
The laws compare an object as a key by identity, or by its text for a subclass of str. The entries of client.py say so, these do not.
Checked on 3.15.2 with a class K with the hash and == of a text.
Sentence for xmlrpc-dispatcher, xmlrpc-request-handler (dict of accept_encodings) and xmlrpc-servers:
"An object of a subclass of str has its text in the state under 'text of'; as a key, or as a member of a set, it is found by this text, with the hash and == of str. Every other object as a key is asked for its hash and is equal to itself only, so an object with an == of its own, a float equal to an int and an instance of a subclass of tuple are not covered."
With this sentence the rows would pass, except that system_multicall also needs:
"call_list is a value: a list that a called function changes meanwhile is not said."

## Other limits that the English lacks (no verdict rests on them alone)
- all four: str() or repr() of an object that gives a subclass of str has the mark of a missing shape (Xr entries say it; `_dispatch` on 3.15.2 gives the normal text).
- xmlrpc-dispatcher: set() of what _listMethods gives is asked by iter and next; CPython copies a set, or a subclass of set, without its __iter__ and without hashing again.
- xmlrpc-dispatcher: in system_methodHelp the repr of the name is asked when the KeyError of the second lookup is made (said for servers only).
- xmlrpc-request-handler: rpc_paths is a value: a list that an == changes meanwhile is not said.
- xmlrpc-request-handler: getattr(self, '_dispatch', None) reads the state; a property that raises is not said.
- xmlrpc-request-handler, xmlrpc-dispatcher: for an object the lookup of _marshaled_dispatch and of encode comes in CPython before the other arguments are read; here it is one step after (only seen when self.path or self.encoding is missing too).
- xmlrpc-servers: "That the dicts are new objects is by the body" should say that the proposition does not state it, as the dispatcher entry does.
- wording: "repr() of a container has the mark" (request-handler, servers) is not what Dt.Repr does: it is a call "repr".

## Inputs that the authors removed
Bytes as content-encoding, repr of containers, an object path against a text, a tuple path that is missing: all written. None is a common case.
Text as headers: not written, but the law is right (get is an AttributeError, [] is a call).
Headers as a plain dict: written; real handlers have an HTTPMessage.

## Not checked line by line
The proofs (iff lemmas, Settled); Xr/Marsh, Unm and Transport beyond the definitions used here; hexN; the JSON side of the difftest and Xs/Diff.lean's world. Nothing was built or run in Lean.

## Patterns
- Each law is a relation next to a monadic body with an iff; the computed parts (Parts, Named, Weighs, StoreAt, SortedAt) are real specifications, the rest is an order of calls (rule A).
- Definitions shared with client.py came over, their limits did not.
