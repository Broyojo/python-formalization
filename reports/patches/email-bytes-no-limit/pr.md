# gh-78981: Fix adding binary content to emails if max_line_length is None

```python
from email.message import EmailMessage
from email import policy

m = EmailMessage(policy=policy.HTTP)
m.set_content(b"data", "application", "octet-stream")
# TypeError: 'NoneType' object cannot be interpreted as an integer
```

`max_line_length` may be 0 or None for no limit, and `email.policy.HTTP` has None. gh-135307 fixed this for text, but `set_bytes_content()` still passes None on as `wrapcol`. It now passes 0, which means no wrapping.

This is the part of gh-123581 that is still needed. That PR has conflicts, as the code has changed since.
