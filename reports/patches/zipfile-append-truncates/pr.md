# gh-XXXXXX: Don't truncate an existing file in ZipFile mode 'a'

If an existing file cannot be opened with `r+b`, `ZipFile(path, 'a')` went on to `w+b` and `wb`, which truncate it. If the file exists, the exception is now raised. Files that do not exist yet are created as before.
