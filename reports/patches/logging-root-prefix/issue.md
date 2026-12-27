<!-- title: logging: a logger named "r" does not become the parent of an existing logger "r.x" -->
### Bug report

```python
import logging

child = logging.getLogger("r.x")
parent = logging.getLogger("r")
print(child.parent)
```

This prints `<RootLogger root (WARNING)>`. Expected: `<Logger r (WARNING)>`, as for any other name, and as for these names if `r` is created first.

So the handlers and the level of `r` have no effect on `r.x`, and its messages are lost for them. Whether this happens depends on the order of the `getLogger()` calls, that is, of imports.

The names `ro` and `roo` have the same problem. `Manager._fixupChildren()` checks whether the current parent is already below the new logger with `c.parent.name[:namelen] != name`. The current parent is the root logger here, and its name, `root`, starts with `r`.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-logging-root-prefix-parent](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-logging-root-prefix-parent.yaml)
