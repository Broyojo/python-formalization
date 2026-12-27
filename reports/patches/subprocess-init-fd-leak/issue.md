<!-- title: subprocess.Popen leaks pipe descriptors if the encoding is unknown -->
### Bug report

```python
import os
import subprocess

PIPE = subprocess.PIPE
print(len(os.listdir("/proc/self/fd")))
for i in range(100):
    try:
        subprocess.Popen(["true"], stdin=PIPE, stdout=PIPE, stderr=PIPE,
                         encoding="nonsense")
    except LookupError:
        pass
print(len(os.listdir("/proc/self/fd")))
```

This prints 4 and 204 on Linux: each failed call leaves two descriptors open. Expected: the same number twice.

`Popen.__init__` creates all pipes first and then a file object for each. If one of these cannot be created, the cleanup closes the file objects that exist and the child's ends, but not our ends of the pipes that have no file object yet. A wrong `errors` argument does the same.

A comment in the code says that exceptions there may leak descriptors, so this may be known, but I found no issue about it. gh-87474 fixed a similar leak a few lines earlier.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-subprocess-init-fd-leak](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-subprocess-init-fd-leak.yaml)
