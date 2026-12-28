# gh-XXXXXX: Add up functions with the same label in cProfile

`Profile.snapshot_stats()` kept only the last of several code objects with the same file name, line number and name, for example the generated `__init__()` methods of dataclasses. Their calls and times are now added up, as in `profile.Profile` and `pstats.Stats.strip_dirs()`.

If one such function calls another one with the same label, the cumulative time of the inner call is counted in both, as `strip_dirs()` does.
