<!-- title: email: parameters after a value that ends in a backslash are lost -->
### Bug report

```python
from email.message import Message

msg = Message()
msg["Content-Type"] = "text/plain"
msg.set_param("path", "C:\\dir\\")
msg.set_param("name", "x.txt")

print(msg.get_param("path"))
print(msg.get_param("name"))
```

This prints

```
C:\dir"; name="x.txt
None
```

Expected: `C:\dir\` and `x.txt`.

`set_param()` writes the header correctly: the value is `"C:\\dir\\"`. To find the end of a quoted value, `_parseparam()` counts the quotes and leaves out those after a backslash. It does not see that this backslash is itself escaped, so it does not count the closing quote, and the next parameter becomes part of the value.

The same happens when such a header is parsed from a message, so `get_filename()` and `get_boundary()` can also be wrong. If another parameter is set, the header is written again from the wrong values.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-email-param-backslash](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-email-param-backslash.yaml)
