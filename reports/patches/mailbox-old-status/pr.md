# gh-XXXXXX: Ignore leftover Status headers when converting messages to mbox

When a Maildir, MH or Babyl message is converted to `mboxMessage` or `MMDFMessage`, the copied `Status` and `X-Status` headers are now deleted before the flags are set. The conversion in the other direction already deletes them. The original message is not changed.
