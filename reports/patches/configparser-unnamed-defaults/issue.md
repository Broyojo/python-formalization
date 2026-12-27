<!-- title: ConfigParser(defaults, default_section=UNNAMED_SECTION) raises AttributeError -->
### Bug report

```python
import configparser

configparser.ConfigParser(
    {"a": "1"},
    default_section=configparser.UNNAMED_SECTION,
    allow_unnamed_section=True,
)
```

```
AttributeError: 'ConfigParser' object has no attribute '_allow_unnamed_section'
```

Expected: a parser whose `defaults()` are `{"a": "1"}`. `RawConfigParser` with the same arguments gives that. So does `ConfigParser` if the defaults are added later with `read_dict()`.

`__init__()` reads the defaults before it sets `_allow_unnamed_section`, and `ConfigParser` needs that attribute to add the unnamed section.

It needs the unnamed section as the default section, so it should be rare.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-configparser-init-unnamed-defaults](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-configparser-init-unnamed-defaults.yaml)
