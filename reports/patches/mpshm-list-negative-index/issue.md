<!-- title: ShareableList: an index below -len(list) corrupts the list instead of raising IndexError -->
### Bug report

```python
from multiprocessing.shared_memory import ShareableList

sl = ShareableList([1, 2, 3])
print(sl[-4])
sl[-4] = 99
print(list(sl))
sl.shm.close()
sl.shm.unlink()
```

prints

```
113
[b'\x01', 2, 113]
```

Both uses of `sl[-4]` should raise `IndexError`, as `sl[3]` does. Instead the first reads the internal format table of the list and the second overwrites it. For a list of `n` items this affects the indexes from `-n-1` to `-2n-1`. `sl[-1]` on an empty `ShareableList` raises `ValueError: not enough values to unpack`.

`__getitem__()` and `__setitem__()` add the length to a negative index, but do not check that the result is not negative. It is then used as an index into `_allocated_offsets`, where it counts from the end.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
