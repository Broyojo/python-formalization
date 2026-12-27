# gh-XXXXXX: Remove resolved options from their mutually exclusive group in argparse

With `conflict_handler='resolve'`, an action without any option strings left was removed from the parser and its argument group, but stayed in its mutually exclusive group. If that group is required, the error message still named the removed option.

It is now removed from that group too. Setting `action.container` to the mutually exclusive group does not work: the action would then stay in the argument group and be shown in the help.

If the removed option was the only one in a required group, every command line is still an error, as for any empty required group.

Added a regression test.
