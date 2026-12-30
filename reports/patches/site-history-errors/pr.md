# gh-XXXXXX: Do not ignore all errors when writing the history file

`write_history()` now compares the `errno` of the exception with `EROFS`. The test calls the function that `site.register_readline()` registers with `atexit`, for errors that are ignored and for errors that are not.
