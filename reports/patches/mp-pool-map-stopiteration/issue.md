<!-- title: multiprocessing: Pool.map() silently loses results if the function raises StopIteration -->
### Bug report

```python
from multiprocessing import Pool

def f(x):
    if x == 1:
        next(iter(()))  # raises StopIteration
    return x

if __name__ == '__main__':
    with Pool(1) as pool:
        print(pool.map(f, range(8), chunksize=2))
        print(pool.map(f, range(8), chunksize=4))
```

prints

```
[0, None, 2, 3, 4, 5, 6, 7]
[0, None, None, None, 4, 5, 6, 7]
```

Any other exception is raised by `map()`. With more than one worker the first line can also be `[0, 2, 3, 4, 5, 6, 7]`, so results are at the wrong index.

`mapstar()` in `Lib/multiprocessing/pool.py` is `list(map(*args))`. `list()` takes the `StopIteration` for the end of the chunk, and the short list is then assigned to a slice of the result. `starmap()` has the same problem, and so do `imap()` and `imap_unordered()` with `chunksize` above 1.

`list(map(f, range(8)))` stops early too, but it gives `[0]`, not a list with holes. `ProcessPoolExecutor.map()` raises `RuntimeError`.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
