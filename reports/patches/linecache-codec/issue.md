<!-- title: linecache.getline() raises if the source cannot be decoded (non-text codec, or loader error) -->
### Bug report

The docs of `linecache.getline()` say: "This function will never raise an exception --- it will return `''` on errors". Most decoding errors are handled (gh-92336), but some still get out.

1\. A file whose coding cookie names a codec that is not a text encoding:

```python
import linecache

with open("example.py", "w") as f:
    f.write("# coding: hex\nx = 1\n")
print(repr(linecache.getline("example.py", 2)))
```

```
LookupError: 'hex' is not a text encoding; use codecs.decode() to handle arbitrary codecs
```

`# coding: undefined` gives a `UnicodeError`. An unknown codec name gives `''`, as documented.

2\. The source comes from a module's loader, and `get_source()` fails to decode it. `zipimporter.get_source()` always decodes as UTF-8, so for a Latin-1 module in a zip file even `traceback` fails:

```python
import sys, traceback, zipfile

with zipfile.ZipFile("lib.zip", "w") as zf:
    zf.writestr("mod.py", "# coding: latin-1\nname = 'caf\xe9'\ndef f(): 1/0\n".encode("latin-1"))
sys.path.insert(0, "lib.zip")
import mod
try:
    mod.f()
except ZeroDivisionError:
    traceback.print_exc()
```

`print_exc()` raises instead of printing the traceback:

```
UnicodeDecodeError: 'utf-8' codec can't decode byte 0xe9 in position 29: invalid continuation byte
```

Expected: `''` in the first example, and the `ZeroDivisionError` traceback in the second. Both cases are rare.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-linecache-getline-raises](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-linecache-getline-raises.yaml)
