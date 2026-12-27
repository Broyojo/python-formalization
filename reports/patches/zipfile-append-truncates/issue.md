<!-- title: zipfile: ZipFile(path, 'a') truncates an existing archive that it cannot read -->
### Bug report

```python
import os
import zipfile

with zipfile.ZipFile("logs.zip", "w") as z:
    z.writestr("old.txt", "important")
os.chmod("logs.zip", 0o200)

with zipfile.ZipFile("logs.zip", "a") as z:
    z.writestr("new.txt", "data")

os.chmod("logs.zip", 0o600)
print(zipfile.ZipFile("logs.zip").namelist())
```

This prints `['new.txt']`: `old.txt` is lost, and there was no exception. Expected: `PermissionError` when the archive is opened, and an unchanged file. (Do not run it as root, who can read the file.)

For mode `'a'`, `ZipFile` tries to open the file with `r+b`, then `w+b`, then `wb`. The other modes are meant for a file that does not exist yet, but they are tried after any `OSError`. Here `r+b` and `w+b` fail because the file is not readable, and `wb` truncates it. After another error in `r+b`, such as a temporary one on a network drive, `w+b` would do the same.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-zip-append-erases](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-zip-append-erases.yaml)
