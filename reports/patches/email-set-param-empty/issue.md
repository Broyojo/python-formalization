<!-- title: email: Message.set_param() adds a second parameter if the old value is empty -->
### Bug report

```python
from email.message import Message

msg = Message()
msg['Content-Type'] = 'text/plain; charset=""'
msg.set_param('charset', 'utf-8')
print(msg['Content-Type'])         # text/plain; charset=""; charset="utf-8"
print(repr(msg.get_param('charset')))   # ''
```

Expected: `text/plain; charset="utf-8"`. The documentation of `set_param()` says that an existing parameter is replaced.

`set_param()` tests `if not self.get_param(...)`, which is also true for an empty value. The same happens for `charset=` and for `charset` without a value.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-email-set-param-empty](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-email-set-param-empty.yaml)
