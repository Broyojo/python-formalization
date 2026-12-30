<!-- title: multiprocessing: Pool.map() with chunksize=0 returns a list of None without calling the function -->
### Bug report

```python
from multiprocessing import Pool

if __name__ == '__main__':
    items = [1, -2, 3]
    with Pool(2) as pool:
        print(pool.map(abs, items, chunksize=len(items) // 4))
```

prints

```
[None, None, None]
```

The chunk size is 0 here, and `abs` is never called. The same happens for a negative chunk size, and in `starmap()`, `map_async()` and `starmap_async()`.

`imap()` and `imap_unordered()` raise `ValueError: Chunksize must be 1+, not 0`, and `ProcessPoolExecutor.map()` raises `ValueError` too. The documentation of `map()` says that *chunksize* is a positive integer.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
