# gh-XXXXXX: Fix pathlib.Path.glob() for a root directory and a pattern that ends in a slash

`Path('/').glob('**/')` and `Path('/').rglob('')` gave `Path('.')` for the root itself, because the last character of each path was removed. Such patterns now use `_filter_trailing_slash()`, as patterns that end in `**` already do. It leaves the anchor alone.
