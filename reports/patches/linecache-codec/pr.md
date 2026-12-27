# gh-XXXXXX: Don't raise from linecache.getline() if the source cannot be decoded

`linecache.getline()` is documented to never raise, but `updatecache()` let some decoding errors through:

- `LookupError` for a coding cookie such as `hex`, which is not a text encoding, and `UnicodeError` for `undefined`;
- any `SyntaxError`, `LookupError` or `UnicodeError` from the `get_source()` method of a loader.

It now handles the same errors in all three places where source is decoded: files, loaders and archives. If a loader fails, the lookup goes on as it already does after `ImportError`. So for a Latin-1 module in a zip file, where `zipimporter.get_source()` fails, the source is now read from the archive with the right encoding, and `traceback` can print it.

Added tests for each case.
