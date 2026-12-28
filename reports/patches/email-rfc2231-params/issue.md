<!-- title: email: changing one header parameter damages other non-ASCII parameters, such as the filename -->
### Bug report

```python
from email.message import Message

msg = Message()
msg['Content-Disposition'] = "attachment; size=3; filename*=utf-8''%C3%A9.pdf"
print(msg.get_filename())                       # é.pdf
msg.del_param('size', 'Content-Disposition')
print(msg.get_filename())                       # Ã©.pdf
```

The same happens to other RFC 2231 encoded parameters when `set_param()` replaces a parameter, and with `set_type()`. `set_boundary()` writes the `repr()` of a tuple:

```python
msg = Message()
msg['Content-Type'] = "multipart/mixed; name*=utf-8''%C3%A9"
msg.set_boundary('b')
print(msg['Content-Type'])
# multipart/mixed; name=('utf-8', '', '"Ã©"'); boundary="b"
```

The generator calls `set_boundary()` for a multipart without a boundary, so `as_string()` is enough for this.

In a parsed RFC 2231 value each character stands for one octet (see the comment in `email.utils.decode_params()`). These methods write the value back as if it were text, so it is encoded a second time.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-email-boundary-rfc2231](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-email-boundary-rfc2231.yaml)
