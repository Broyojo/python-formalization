<!-- title: TypeVarTuple generic rejects an argument followed by an unpacked arbitrary-length tuple -->
### Bug report

```python
from typing import Generic, TypeVar, TypeVarTuple

T, S, Ts = TypeVar("T"), TypeVar("S"), TypeVarTuple("Ts")

class C(Generic[T, *Ts, S]): ...

C[*tuple[str, ...]]        # OK
C[*tuple[str, ...], int]   # OK
C[int, *tuple[str, ...]]   # TypeError
```

```
TypeError: Too few arguments for <class '__main__.C'>; actual 2, expected at least 3
```

Expected: `C[int, *tuple[str, ...], str]`. `T` is `int`, and `S` is filled from the unbounded tuple, as it already is in the first line. `tuple[T, *Ts, S]` and `typing.Tuple[T, *Ts, S]` fail in the same way.

[PEP 646](https://peps.python.org/pep-0646/#splitting-arbitrary-length-tuples) allows this: the unbounded tuple is assumed to have enough items for the remaining type variables.

`_typevartuple_prepare_subst()` fills the parameters after the `TypeVarTuple` with `plen - right - left - typevartuple_index - 1` items. `left` counts arguments before the unbounded tuple, which belong to the parameters before the `TypeVarTuple`, so it should not be subtracted here.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-typing-unbounded-tuple-after-argument](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-typing-unbounded-tuple-after-argument.yaml)
