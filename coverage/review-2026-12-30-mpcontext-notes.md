# Lib/multiprocessing/context.py: 51 rows, 50 FAITHFUL, 1 HOLLOW

## HOLLOW
_force_start_method (388), mpctx-methods. ForceStartAt/forceStart (Cx/Start.lean:109-115) get the text of the KeyError through repA(method),
so a failure of repr becomes the outcome of the function.
- Input: `_force_start_method(10**5000)`, also `(10**5000,)`. anyObj is false, numT raises limitX, so the law demands
  ValueError('Exceeds the limit (4300 digits)...'). Run on 3.15.2: KeyError, args[0] is the int; only str(e) raises ValueError.
- The entry says "a KeyError with method as its argument", so law and English disagree.
- Second input: a function or method object (V.meth). anyObj (.meth _) is false, so the law puts a call "repr" in the log that Python never makes,
  and an exception of this call would come out. The statement promises ~ for objects.
- Mend: a pure text, never a raise and never a call: ~ when a .meth, or an int over 4300 digits, is in the value (as for .obj and floats).
  Add 10**5000, (10**5000,) and a function to `method` in the difftest.

## The ~ for objects and floats
Allowed: AGENTS.md takes ~ for texts that embed formatted objects, the entry says it, and class and state stay exact.

## Missing limits (notes only)
- A set as start method is a TypeError (unhashable type: 'set'), run on 3.15.2, for get_context() and _force_start_method().
  The entry names list, dict and bytearray only; the frame says that an object has the hash of object. Name the set as left out.
- An unknown name that is a StrEnum member has its own repr in the ValueError ('<E.X: 'zz'>'); whFrame leaves this out in writing.
- That cached_property keeps its value is left out in writing; a plain property would pass. Accepted.
- `from None` is not seen, as __context__ is not modelled (written in whFrame).

## Difference to main
main puts 'forkserver' in _concrete_contexts only if reduction.HAVE_SEND_HANDLE. In 3.15.2 the key is always there, so without
HAVE_SEND_HANDLE get_all_start_methods() lists a method that get_context() refuses. The laws describe 3.15.2 correctly; main has changed this. No new bug found.

## Not checked
No lake, lean or difftest run; proofs and `ck` taken from the build. Windows classes only by reading. Difftest percentages not repeated.
GitHub issues not searched. Files that only the import (managers, pool, ...) reaches belong to other reviewers.
