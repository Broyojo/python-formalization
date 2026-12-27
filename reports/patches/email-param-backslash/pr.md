# gh-XXXXXX: Fix parsing of email parameters that end in a backslash

`email.message._parseparam()` took the closing quote of `"x\\"` for an escaped one, so the parameters after it became part of the value. Escaped backslashes are now skipped as well as escaped quotes. The time is still linear (gh-136063).
