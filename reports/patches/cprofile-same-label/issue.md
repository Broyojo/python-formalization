<!-- title: cProfile drops the calls of functions that have the same file name, line and name -->
### Bug report

```python
import cProfile
from dataclasses import dataclass

@dataclass
class A:
    x: int

@dataclass
class B:
    x: int

def work():
    for i in range(1000):
        A(i)
    for i in range(10):
        B(i)

cProfile.run('work()')
```

The report has one line for the two `__init__()` methods, `<string>:2(__init__)`, with 10 calls (1000 on 3.14; it depends on the order of the entries). It should have 1010. The calls and the times of the other method are in no line, and the first line says `14 function calls` instead of 1014.

`profile.Profile` reports 1010.

Generated `__init__()` methods of dataclasses usually have the same label, `('<string>', 2, '__init__')`. The same happens with two lambdas on one line. `Profile.snapshot_stats()` stores the numbers of each code object in `self.stats[label]` and overwrites what is there. For the callers the same method does add the numbers up.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-cprofile-same-label](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-cprofile-same-label.yaml)
