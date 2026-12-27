# gh-XXXXXX: Fix AttributeError in ConfigParser with defaults for the unnamed section

`ConfigParser.__init__()` read the defaults before it set `_allow_unnamed_section`. If `default_section` is `UNNAMED_SECTION`, reading them needs that attribute. It is now set first.

Added a regression test for `ConfigParser` and `RawConfigParser`.
