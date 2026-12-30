# gh-XXXXXX: Raise ValueError in Pool.map() if chunksize is less than 1

`map()`, `starmap()` and their asynchronous variants now raise the same `ValueError` as `imap()`, instead of returning a list of `None` without calling the function.

An empty iterable still gives an empty list for any chunk size, so code that computes a chunk size of 0 from an empty list keeps working.
