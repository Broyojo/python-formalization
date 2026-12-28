<!-- title: mailbox: converting a Maildir message to mbox takes flags from leftover Status headers -->
### Bug report

```python
import mailbox

text = b"Subject: x\nStatus: RO\nX-Status: D\n\nbody\n"

m = mailbox.MaildirMessage(text)
print(repr(m.get_flags()))                      # '': not read, not deleted
print(repr(mailbox.mboxMessage(m).get_flags()))
```

The second line prints `'ROD'`: an unread message has become one that is read and marked for deletion. Expected: `''`.

`mboxMessage(m)` copies all headers and then adds the flags of `m` with `add_flag()`, which starts from the `Status` and `X-Status` headers that are there. In a Maildir message these headers mean nothing, but they can be left over from an mbox file that the message was in before. `MMDFMessage` does the same, and so do conversions from `MHMessage` and `BabylMessage`.

The opposite conversion already handles this: `_mboxMMDFMessage._explain_to()` deletes both headers.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-mailbox-status-header](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-mailbox-status-header.yaml)
