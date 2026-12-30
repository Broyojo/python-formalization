# gh-XXXXXX: Do not lose results in Pool.map() if the function raises StopIteration

`mapstar()` and `starmapstar()` now call the function in a generator expression, so a `StopIteration` becomes a `RuntimeError` (PEP 479) and is raised by `map()` and `starmap()`, as in `ProcessPoolExecutor.map()`.

The original `StopIteration` cannot be passed on, because it would silently end the iterator of `imap()` with `chunksize` above 1, which uses the same helper.

`imap()` with the default `chunksize=1` is not changed: the `StopIteration` of the function ends the loop, as with the builtin `map()`.
