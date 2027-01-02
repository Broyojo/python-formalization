# revZB: Lib/hmac.py (17), Lib/code.py (17), Lib/copyreg.py (13)

## HOLLOW
- InteractiveInterpreter._showtraceback (code-show). Input: sys.excepthook = a function that raises
  ValueError("own"), then InteractiveInterpreter().runsource("1/0"). The body (:153-154) does
  `e.__context__ = None` and `e = e.with_traceback(e.__traceback__.tb_next)` before it shows e.
  A function without these two lines passes the law (codOwn has one value for e and one symbol
  "exc.__traceback__", stripped or not). By reading, it passes the difftest too: a traceback with
  frames is written down as the same symbol. Run on 3.15.2, it prints something else: the whole
  ZeroDivisionError with "During handling of the above exception, another exception occurred:", and
  a frame of _showtraceback. The notes name the __context__ gap, but this is an explicit effect of
  the body, not the implicit context of the interpreter.
  Mend: put `e.__context__ = None` and the new traceback into the law as steps (or give the call of
  sys.__excepthook__ an argument that holds both), let the stand-in record e.__context__ and whether
  the frame was taken away, and refute both wrong functions.
  Also there: the law is for a text source only. runsource(None) raises AttributeError "'NoneType'
  object has no attribute 'splitlines'" from here, after last_type, last_traceback were set;
  runsource(b"1") shows a TypeError and gives False. Usual wrong types: better inside.

## Is "__context__ is not modelled" allowed?
For all other rows yes: it is the implicit context, and the handled exception stands in the log.

## Missing sentences (no verdict changed)
- _reduce_ex: the TypeError of a self without __getstate__ is raised `from None` (:81-85); not said.
- code-show: that an exception of showsyntaxerror() with no handled exception is an AttributeError
  of None follows from the law, and is not in the English.
- copyreg-extensions: KEY of the first text is str((module, name)); only the second KEY is defined.
- __newobj_ex__: a mapping that is no dict is out (named in the notes; fine for __getnewargs_ex__).

## Possible CPython oddity (not a claim)
- _showtraceback: lineno 0 fills in the LAST line of the source (lines[-1]); today's main has the
  same body (the only difference in Lib/code.py is a lazy import of traceback). Needs a SyntaxError
  made by hand.

## Not checked
No Lean build, audit or difftest was run. The shared helpers (ReadP, Called, FmtA, RepW, loops) were
read only in part and otherwise trusted. hashlib, OpenSSL and HACL themselves are outside by the frame.
