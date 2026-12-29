# Lib/xmlrpc/client.py, 84 rows: 73 FAITHFUL, 11 HOLLOW

## Defects (all run on 3.15.2)
- notAscii (Xr/Values.lean) has bases ["ValueError"]; CPython: UnicodeDecodeError, UnicodeError, ValueError. The difftest compares only type(e).__name__, so it cannot see any wrong base. Seven rows; the real base64.encodebytes never gives such a byte, only a replaced one does.
- An object key of a dict is never a str: Unmarshaller.close (FaultOfAt), MultiCallIterator.__getitem__ (KeyAt).
- `made "DateTime"` / `made "Binary"` are lists for `known`, so isinstance says no, while kindOf/typeM say DateTime / Binary: make_comparable, Binary.__eq__.

## Sentences to add in the entries
- xmlrpc-unmarshaller, xmlrpc-multicall: "Subclasses of str are objects, and as keys they are not found" (if not repaired in the law).
- xmlrpc-unmarshaller: the limits on keys of a struct (object equal to itself only, tuple not said) stand only in xmlrpc-unmarshaller-ends, though end and end_dispatch use the same law.
- xmlrpc-datetime: "make_comparable gives a pair, else the result has the mark of a missing shape."
- xmlrpc-values, -datetime, -marshaller: "str() or repr() of an object that gives a subclass of str has the mark of a missing shape."
- xmlrpc-packets: "Data or a name that is no str is a TypeError" is false for a number as methodname: AttributeError "'int' object has no attribute 'replace'" (the proposition has it right).
- xmlrpc-marshaller: "the value is asked after the first tag is written" does not hold for the limits of an int, which are compared before.
- xmlrpc-binary, -datetime, -marshaller: out.write is looked up before its argument is made in CPython; here the call is one step after it. Seen only by an object whose attribute lookup has effects.

## Citations
- Comments in Xr/Values.lean: escape is :149-152, not :148-151. The `source` fields are right.

## Not checked line by line
- The proofs (`*_iff`, `Le`, `Settled`); the wrong-function theorems were read, not run. No Lean and no difftest run.
- UnicodeObj.unicodeRepr, UnicodeObj.isSpace, Nat.toDigits, the before_iff lemma: taken as given.
- textlibs_pdbout.World and textlibs_os.val, which the difftest builds on.

## Patterns
- Every law is relational and followed by an iff with the body, so gaps can only be in the model's values, not in the shape of the statement.
- Easy bodies: 11 (ProtocolError.__init__, Fault.__init__, DateTime.__str__, getmethodname, xml, end_params, end_fault, and the __init__ of _MultiCallMethod, MultiCallIterator, MultiCall, _Method).
- The limits the authors named are all in the entries; none leaves out a common case.
