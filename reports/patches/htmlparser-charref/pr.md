# gh-XXXXXX: Fix decimal character references before a letter A-F in HTMLParser

With `convert_charrefs=False`, `HTMLParser` did not see the end of a decimal reference in text like `&#169ACME`, because the regex excluded hexadecimal digits after decimal references too. It waited for more input, and `close()` passed the rest of the document to `handle_charref()`.

A decimal reference now ends at the first character that is not a decimal digit, as in the HTML standard. Hexadecimal references are not changed, and a reference at the end of the input still waits for the next `feed()` or `close()`.

Added a regression test.
