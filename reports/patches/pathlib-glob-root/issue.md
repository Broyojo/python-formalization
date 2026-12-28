<!-- title: pathlib: Path('/').glob('**/') gives Path('.') instead of Path('/') -->
### Bug report

```python
from pathlib import Path

print(next(Path('/').glob('**')))     # /
print(next(Path('/').glob('**/')))    # .
print(next(Path('/').rglob('')))      # .
```

Expected: `/` in all three cases. All other results of these calls are absolute, so a program that walks the directories below the root works on the current directory in place of the root, without an error.

For a pattern that ends in a slash, `glob()` removes the last character of every path. For the root that leaves an empty string. For a pattern that ends in `**` there is already a check that leaves the anchor alone (`_filter_trailing_slash()`).

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-pathlib-glob-root-dot](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-pathlib-glob-root-dot.yaml)
