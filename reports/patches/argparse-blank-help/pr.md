# gh-XXXXXX: Fix argparse help for a help text that is blank after %-formatting

`HelpFormatter._format_action()` checked for a blank help text only before expanding it. With `help='%(default)s'`, an empty default left out the line end, so the next entry was printed on the same line, and a default of `' '` raised `IndexError`.

It now also checks the lines that are left after the expansion, and handles "no lines" like a help text that is blank as written.

Added a regression test.
