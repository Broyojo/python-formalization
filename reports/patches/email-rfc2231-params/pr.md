# gh-XXXXXX: Keep RFC 2231 parameters when an email header is rewritten

`Message.set_param()`, `del_param()`, `set_type()` and `set_boundary()` parse the header and write all its parameters again. A parsed RFC 2231 value has one character per octet, but it was encoded again as text (or, in `set_boundary()`, written as the `repr()` of a tuple). The parsed values are now decoded with their charset first, or in `set_boundary()` written back octet by octet, so the parameters that are not changed stay the same.

If the charset is unknown or the octets are not valid in it, `set_param()`, `del_param()` and `set_type()` behave as before.
