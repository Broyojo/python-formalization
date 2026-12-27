<!-- title: singledispatch can pick a base class over an ABC that comes earlier in the MRO -->
### Bug report

The docs of `functools.singledispatch` say that if there is no implementation for a type, "its method resolution order is used to find a more generic implementation". With an ABC between two related bases, a different order is used:

```python
from abc import ABC
from functools import singledispatch

class Base: pass
class Child(Base): pass
class Interface(ABC): pass
class C(Child, Interface, Base): pass

@singledispatch
def f(x): return "object"
f.register(Base, lambda x: "Base")
f.register(Interface, lambda x: "Interface")

print([cls.__name__ for cls in C.__mro__])
print(f(C()))
```

Actual:

```
['C', 'Child', 'Interface', 'Base', 'ABC', 'object']
Base
```

Expected: `Interface` on the second line, since it comes before `Base` in the MRO. A method defined in both classes would be taken from `Interface`.

The cause is in `_c3_mro()`. To find a place for registered ABCs it splits `cls.__bases__` after the last ABC and merges the two parts as separate lists, so the order between `Interface` and `Base` is lost.

This needs a class that lists a base again after an ABC, so it should be rare.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-singledispatch-mro-split](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-singledispatch-mro-split.yaml)
