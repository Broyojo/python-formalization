# gh-XXXXXX: Don't ignore deprecated=True for the argparse version action

`_VersionAction.__init__()` accepted *deprecated* but did not pass it on, so no warning was printed. The other actions, `_HelpAction` included, pass it on.

Added a regression test.
