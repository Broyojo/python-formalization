<!-- title: logging.config: child of a configured logger stays disabled after a second dictConfig() -->
### Bug report

```python
import logging, logging.config

child = logging.getLogger("app.db")
other = logging.getLogger("other")

logging.config.dictConfig({"version": 1})  # disables both
logging.config.dictConfig({
    "version": 1,
    "disable_existing_loggers": False,
    "loggers": {"app": {"level": "INFO"}},
})
print(child.disabled, other.disabled)
```

This prints `True False`. Expected: `False False`.

The second configuration enables `other`, which it does not mention, but not `app.db`, whose parent it configures. All messages of `app.db` are lost without a warning. The same happens with `disable_existing_loggers=True`, although the docs say that existing loggers are disabled "unless they or their ancestors are explicitly named in the logging configuration".

This can happen if a framework configures logging first and the application then configures it for its own package.

`_handle_existing_loggers()` resets the level, handlers and `propagate` of such a child, but not `disabled`. gh-90195 was the same problem for the named logger itself.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-logging-config-child-stays-disabled](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-logging-config-child-stays-disabled.yaml)
