<!-- title: argparse: action='version' ignores deprecated=True -->
### Bug report

```python
import argparse

parser = argparse.ArgumentParser(prog="prog")
parser.add_argument("-V", action="version", version="1.0", deprecated=True)
parser.parse_args(["-V"])
```

This prints only `1.0`. Expected, as for the other actions, `help` included:

```
prog: warning: option '-V' is deprecated
1.0
```

`_VersionAction.__init__()` accepts `deprecated`, but does not pass it on to `Action.__init__()`.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-argparse-version-deprecated](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-argparse-version-deprecated.yaml)
