# gh-XXXXXX: Fix compileall paths for directories with a trailing slash

`compile_file()` compared the parts of `stripdir` with the parts of the file name, and a trailing slash added an empty part that never matched. Trailing separators are now ignored.
