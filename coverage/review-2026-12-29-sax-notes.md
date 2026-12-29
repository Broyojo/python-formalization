# revBH: xmlreader.py, handler.py, _exceptions.py, sax/__init__.py (101 rows)

## Limits that the English lacks
- sax-reader (4 rows HOLLOW): "An instance of a subclass of tuple as the name counts as a tuple of its members for %, which is not said." Better: use PctAt/asTuple of Dt/Help.lean, as other entries do. PctOne in Sx/Reader.lean:UnknownAt sees exact tuples only.
- sax-reader, sax-handler (__getattr__), sax-exceptions (SAXParseException.__str__) (HOLLOW): "A value whose text or repr is written is nested at most 8 deep" (the sentence of the Im and Po entries; reprN 9 gives NOT THE SHAPE beyond it).
- The same three: "A __str__ or __repr__ that gives an instance of a subclass of str is not modelled" (IsText demands NOT THE SHAPE for an object as the answer). In SAXParseException.__str__ and __getattr__ the __format__ of that instance even runs (seen on 3.15.2: FMT), since the compiled body is CONVERT_VALUE + FORMAT_SIMPLE.
- sax-handler: "a function as the argument of error has the mark of a missing shape too" (V.meth is a class or a function; CPython: TypeError for a function and for a class that is no exception).
- sax-make: "each of the two functions has its own default" is in the English, but both laws use the one value cls "the default ErrorHandler"; the proposition says only that it is one fixed object that no call makes.
- sax-make: the second argument None of SAXReaderNotAvailable is not in the proposition (an exception is its classes and text).
- sax-handler, sax-make: that warnings and io can be imported is not said (sax-reader says it for saxutils).

## Checked on 3.15.2 (c.py)
Namedtuple of 1 and 2 members, {} and a dict, a list 10 deep for the features and properties; the bytecode of SAXParseException.__str__; error(None, 5, print, a class); a missing attribute with a class name of 150 characters; make_parser(None), ([[]]), (['nope']); _create_parser(5).

## Not checked line by line
- The proof scripts, the *_wrong theorems (only their list and docstrings), the generators inherited from textlibs_imaplib/shelve/xmlrpc/pdbout, UnicodeObj.unicodeRepr, bytesRepr, cutUtf8, and the row of ceval.c cited in Xr/Transport.lean.
- No Lean and no difftest was run; that the theorems build is taken from the gate.

## Patterns
- The entries are iff laws over a world that is asked; success, failure, order and state are in each. Every row has its own conjunct, also the constant bodies, whose Lean value is shared (fixed nothing).
- The defects come from shared helpers (PctOne, reprN 9), whose limits are written in the entries of the modules where they were made and were not carried over. saxutils/expatreader rows that use strN, reprN or PctOne have the same question.
- The difftest never makes a namedtuple name or a deep container, so its 100% says nothing about them.
